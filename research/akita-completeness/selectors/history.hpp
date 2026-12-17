#pragma once
#include "points.hpp"
#include <sstream>
P bits(const P& z){
    P out(z.size()*32);
    negative(out,0,z);
    return out;
}
P formal(const P& setup,const P& x,int d){
    assert(x.size()%d==0 && x.size()<=setup.size());
    P p(2*d);
    for(int j=0;j<int(x.size())/d;j++){
        auto u=slice(x,j,d);
        if(!zero(u))accumulateProduct(p,u,slice(setup,j,d));
    }
    return p;
}
void store(P& w,int& i,const P& a){
    assert(i>=0 && i+int(a.size())<=int(w.size()));
    copy(a.begin(),a.end(),w.begin()+i);
    i+=a.size();
}
void quotient(P& w,int& i,const P& p,int count){
    P high=slice(p,1,p.size()/2);
    digits(w,i,high,count==11?8:16,count,high.size());
    i+=high.size()*count;
}
struct History : Prefix {
    Opening::Coins coins;
    P e0,e1,e2,d0,d1,open1,q0,q1;
    vector<int8_t> masks;
    P mask(int level,int row) const{
        int n=level==2?128:2048,step=level==0?32:level==1?16:1;
        int offset=(level==0?0:level==1?65536:65536+110*128)+n/step*row;
        P c(n);
        for(int j=0;j<n/step;j++)c[step*j]=masks.at(offset+j);
        return c;
    }
    P consistency(int level,const P& values){
        int n=level==0?64:128;
        int rows=level==0?1024:110;
        P out(4*n);
        for(int r=0;r<rows;r++){
            if(zero(slice(values,r,4*n)))continue;
            P c(n);
            auto maskRow=mask(level,r);
            for(int i=0;i<n;i++)c[i]=maskRow[(2048/n)*i];
            for(int t=0;t<4;t++){
                P prod(2*n);
                accumulateProduct(prod,c,slice(values,4*r+t,n));
                for(int j=n;j<2*n;j++){
                    auto& dest=out[t*n+j-n];
                    dest=center(dest+prod[j]);
                }
            }
        }
        return out;
    }
    void randomResponse(){
        P z(128*1024);
        for(int b=0;b<30;b++){
            auto c=mask(2,b);
            for(int j=0;j<1024;j++){
                auto x=convolution(c,slice(S2,1024*b+j,128));
                for(int l=0;l<128;l++)z[128*j+l]+=x[l];
            }
        }
        digits(Z,0,z,16,3,128);
        Z=pack(Z);
    }
    P f0,f1,resp=P(256*2048),out0;
    P chain(P& w,int& offset,const vector<P>& products,const P& opening,int depth){
        P x;
        for(const auto& poly:products){
            auto a=reduced(poly);
            x.insert(x.end(),a.begin(),a.end());
        }
        P y=bits(x),h=bits(reduced(opening)),first=y;
        for(int d:{128,64}){
            P v=formal(setup,y,d),z=formal(setup,h,d);
            store(w,offset,y);
            assert(h.size()==size_t(d)*64);
            store(w,offset,h);
            quotient(w,offset,v,depth);
            quotient(w,offset,z,depth);
            h=bits(reduced(z));
            y=bits(reduced(v));
        }
        return first;
    }
    void first(const P& tape){
        assert(tape.size()==2560*2048);
        copy_n(tape.begin(),setup.size(),setup.begin());

        for(int r=4;r<60;r++){
            int b=(r-4)%6;
            auto v=slice(tape,43*r,2048);
            for(int k=0;k<2048;k++)earlier[b*2048+k]=center(earlier[b*2048+k]+v[k]);
            S[r].emplace_back(2*r,mask(0,live[b]));
        }
        vector<P> bs(8,P(512));
        for(int a=0;a<6;a++){
            int b=live[a];
            auto v=slice(earlier,a,2048);
            P y(11*2048);
            digits(y,0,v,8,11,256);
            for(int l=0;l<11;l++){
                int j=16768+11*b+l;
                S[j/256].emplace_back(j%256,slice(y,l,2048));
            }
            for(int j=0;j<88;j++)
                accumulateProduct(bs[b/128],slice(tape,88*(b%128)+j,256),slice(y,j,256));
        }
        e0=coins.rootPartials();
        P open0(1024*256*11);
        digits(open0,0,e0,8,11,256);
        d0=formal(tape,open0,256);
        q0=consistency(0,e0);
        assert(zero(q0));
        for(int j=0;j<1408;j++){
            P v=slice(open0,j,2048);
            if(!zero(v))S[60+j/256].emplace_back(j%256,v);
        }
        out0=P(57546368-28032*2048);
        int i=(256+2048)*11;
        for(auto& v:bs)quotient(out0,i,v,11);
        quotient(out0,i,d0,11);
        assert(i==50688);
        f0=chain(out0,i,bs,d0,11);
        assert(i==int(out0.size()));
        out0.resize(67*2048);
        for(int h=0;h<67;h++){
            P x=slice(out0,h,2048);
            if(!zero(x))S[109].emplace_back(128+h,x);
        }
        for(int r=0;r<110;r++){
            P product(4096);
            for(auto& [j,x]:S[r])accumulateProduct(product,x,slice(setup,j,2048));
            put(T,r,reduced(product));
        }
        digits(td,0,T,16,8,256);
    }
    void secondLevel(){
        P aq(4096);
        for(int r=0;r<110;r++)if(!S[r].empty()){
            auto c=mask(1,r);
            for(auto& [j,x]:S[r]){
                auto y=convolution(c,x);
                for(int t=0;t<2048;t++)resp[j*2048+t]+=y[t];
            }
            accumulateProduct(aq,c,slice(T,r,2048));
        }
        for(int j=0;j<256;j++){
            auto y=slice(resp,j,2048);
            if(!zero(y))accumulateProduct(aq,y,slice(setup,j,2048),-1);
        }
        assert(zero(reduced(aq)) && zero(slice(resp,0,2048)));
        digits(S2,0,resp,16,3,2048);
        e1=coins.nextPartials(*this);
        open1.resize(110*512*8);
        digits(open1,0,e1,16,8,256);
        d1=formal(setup,open1,256);
        q1=consistency(1,e1);
        int start=12288*128;
        store(S2,start,open1);
        assert(start==15808*128);
        store(S2,start,td);
        digits(S2,start,q1,16,8,512);
        start+=512*8;
        quotient(S2,start,aq,8);
        vector<P> bs;
        for(int s=0;s<4;s++){
            bs.push_back(B(s));
            assert(!zero(reduced(bs.back())));
            quotient(S2,start,bs.back(),8);
        }
        quotient(S2,start,d1,8);
        f1=chain(S2,start,bs,d1,8);
        assert(start==3908608);
        S2=pack(S2);
        e2=coins.tracePartials(S2);
        digits(E,0,e2,16,8,128);
        randomResponse();
    }
    explicit History(const P& tape){
        masks.resize(65536+140*128);
        ifstream f("masks",ios::binary);
        f.read(reinterpret_cast<char*>(masks.data()),masks.size());
        assert(f&&f.peek()==EOF);
        first(tape);
        secondLevel();
        assert(!repeated(*this));
    }
    vector<int> allowed(int r,bool suffix) const {
        vector<int> js;
        for(int h=32*r;h<32*(r+1);h++){
            if(h<4||(h>=172&&h%43==0))continue;
            bool skip=false;
            for(int b=0;b<110;b++)for(auto& col:S[b])
                if(col.first==h && !((r==4||r==5)&&b==109))skip=true;
            if(skip)continue;
            if(!suffix && h%32>=5 && h%32<17)continue;
            for(int j=0;j<16;j++)js.push_back(h%32*16+j);
        }
        return js;
    }
};
P loadTape(const string& path){
    P u(2560*2048);
    vector<uint32_t> raw(u.size());
    ifstream f(path,ios::binary);
    f.read(reinterpret_cast<char*>(raw.data()),sizeof(uint32_t)*raw.size());
    assert(f&&f.peek()==EOF);
    for(unsigned j=0;j<u.size();j++){assert(raw[j]<q);u[j]=center(raw[j]);}
    return u;
}
bool eligible(const vector<int>& active,int b,int j){
    int t=image(b,j);
    return t>=0 && t%10>=5 && count(active.begin(),active.end(),t/10);
}

bool freeHigh(int h){
    if(h<320||h>=640||h%43==0)return false;
    for(int b:live)if(11*b/8<=h&&h<=(11*b+10)/8)return false;
    return true;
}
void highRank(const History& p,const vector<int>& active){
    vector<int> cols;
    for(int j=0;j<1024;j+=4){
        bool ok=true;
        for(int a=5;a<10;a++)if(!freeHigh(64*a+j/16))ok=false;
        if(ok)cols.push_back(j);
    }
    Basis b;
    for(int i:active){
        vector<K> v;
        for(int j:cols)v.push_back(project(p.S2,1024*i+j));
        if(!b.insert(v))cout<<"missing A2 block "<<i<<endl;
    }
    cout<<"high "<<root<<" common="<<cols.size()<<" rank="<<b.rows.size()<<"/"<<active.size()<<endl;
    assert(b.rows.size()==active.size());
}
