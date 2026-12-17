#pragma once
#include "profiles.hpp"

namespace Earlier {
using Scalar=uint32_t;
using Words=vector<Scalar>;
constexpr int channels=34*16, degree=16, shifts=128-degree;
constexpr int samples=132;
using Square=array<int,4>;

Square rectangle(int c) {
    assert(0<=c&&c<channels);
    int i=c/16<24?16+c/16:128+c/16-24;
    int j=i+(i<40?120:30);
    return {i,j,i+88,j+88};
}
int sign(int t){return t==0||t==3?1:-1;}

inline Scalar multiplyAdd(Scalar a,Scalar b,Scalar c) {
    U x=U(b)*c+a;
    U y=Scalar(x)+99*(x>>32);
    U z=Scalar(y)+99*(y>>32);
    return Scalar(z>=q?z-q:z);
}
void addScaled(Scalar* __restrict a,const Scalar* __restrict b,Scalar c,int n) {
    for(int j=0;j<n;j++)a[j]=multiplyAdd(a[j],b[j],c);
}
void shift(Words& a,int start,int length,int step) {
    for(int i=start+length-step;i<start+length;i++)assert(a[i]==0);
    std::move_backward(a.begin()+start,a.begin()+start+length-step,a.begin()+start+length);
    fill_n(a.begin()+start,step,0);
}

constexpr array<int,7> lengths={128,256,256,256,256,256,2048};
int stride(int k){return 2*lengths[k]-128+degree+1;}
int start(int k){
    int offset=0;
    for(int i=0;i<k;i++)offset+=stride(i);
    return offset;
}

struct Column {
    Words products=Words(start(7));
    Words lift=Words(channels*(degree+2));
    int deg=0;
    bool live()const{return deg<=degree;}
    void step(int current) {
        if(++deg>degree)return;
        shift(lift,0,(deg+1)*channels,channels);
        for(int k=current;k<7;k++)shift(products,start(k),stride(k),1);
    }
    void subtract(const Column& pivot,Scalar c,int pos) {
        assert(pivot.deg<=deg);
        addScaled(products.data()+pos,pivot.products.data()+pos,c,int(products.size())-pos);
        addScaled(lift.data(),pivot.lift.data(),c,(pivot.deg+1)*channels);
    }
};

vector<Column> build(const History& p){
    vector<Column> result(channels);
    for(int c=0;c<channels;c++){
        auto& col=result[c];
        col.lift[c]=1;
        Square hs=rectangle(c);
        for(int l=0;l<4;l++){
            int idx=16*hs[l]+c%16;
            for(int k=0;k<7;k++){
                int n=lengths[k],slot=128*idx/n;
                const auto& src=k==0?p.f0:k<=4?p.td:k==5?p.open1:p.resp;
                int limit=k>=1&&k<=4?64*(cuts[k]-cuts[k-1]):int(src.size())/n;
                if(slot>=limit)continue;
                int origin=n*(slot+(k>=1&&k<=4?64*cuts[k-1]:0));
                for(int i=0;i<n;i++){
                    auto& v=col.products.at(start(k)+128*idx%n+i);
                    v=mod(v+sign(l)*src.at(origin+i));
                }
            }
        }
    }
    return result;
}

vector<Words> shortDirections(const History& p) {
    auto basis=build(p);
    for(int k=0;k<7;k++){
        for(int pos=start(k);pos<start(k+1);pos++){
            Column* pivot=nullptr;
            for(auto& x:basis)if(x.live()&&x.products[pos]&&(!pivot||x.deg<pivot->deg))pivot=&x;
            if(!pivot)continue;
            Scalar scale=q-inv(pivot->products[pos]);
            for(auto& x:basis)if(&x!=pivot&&x.live()&&x.products[pos]){
                x.subtract(*pivot,mult(scale,x.products[pos]),pos);
                assert(!x.products[pos]);
            }
            pivot->step(k);
        }
    }
    mt19937_64 rng(617081);
    vector<Words> out(samples,Words(channels*(degree+1)));
    int count=0;
    for(auto& x:basis)if(x.live()){
        count++;
        assert(all_of(x.products.begin(),x.products.end(),[](Scalar z){return !z;}));
        for(auto& v:out)addScaled(v.data(),x.lift.data(),rng()%q,(x.deg+1)*channels);
    }
    assert(count>=samples);
    return out;
}

P channelValues(const Words& v,int c,int power) {
    assert(power>=0&&power<shifts);
    P y(128);
    for(int j=0;j<=degree;j++)y[power+j]=center(v[j*channels+c]);
    return y;
}
P lowValues(const Words& v,int power) {
    P out(256*2048);
    for(int c=0;c<channels;c++){
        auto y=channelValues(v,c,power);
        auto hs=rectangle(c);
        for(int l=0;l<4;l++)
            for(int k=0;k<128;k++){
                auto& x=out[2048*hs[l]+128*(c%16)+k];
                x=center(x+sign(l)*y[k]);
            }
    }
    return out;
}
void save(const vector<Words>& cols,const string& path) {
    ofstream out(path,ios::binary);
    assert(int(cols.size())==samples);
    for(auto& v:cols){
        assert(int(v.size())==channels*(degree+1));
        out.write(reinterpret_cast<const char*>(v.data()),sizeof(Scalar)*v.size());
    }
    out.close();
    assert(out.good());
}
vector<Words> read(const string& path) {
    vector<Words> cols(samples,Words(channels*(degree+1)));
    ifstream f(path,ios::binary);
    for(auto& v:cols){
        f.read(reinterpret_cast<char*>(v.data()),sizeof(Scalar)*v.size());
        assert(f&&all_of(v.begin(),v.end(),[](Scalar x){return x<q;}));
    }
    assert(f.peek()==EOF);
    return cols;
}
int patterns(const string& name) {
    assert(name=="field"||name=="alternating"||name=="constant");
    return name=="field"?8:name=="alternating"?2:1;
}
void dumpSource(const History& p,const string& path) {
    ofstream out(path,ios::binary);
    for(auto x:p.S2){
        assert(abs(x)<=16);
        out.put(char(int8_t(x)));
    }
    out.close();
    assert(out.good());
}
}
