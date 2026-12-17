#pragma once
#include "rank.hpp"
using Small=vector<int>;
P linear(const P& setup,const P& x,int width,int n){
    assert(int(x.size())==width*128);
    P t(n*128);
    for(int r=0;r<n;r++){
        P out(256);
        for(int j=0;j<width;j++) {
            auto v=slice(setup,r*width+j,128);
            if(!zero(v))accumulateProduct(out,v,slice(x,j,128));
        }
        put(t,r,reduced(out));
    }
    return t;
}
struct Law {
    Prefix p;
    vector<int> active;
    bool same;
    P raw=P(300*128), D;
    explicit Law(bool distinct){
        p.material(23915804);
        p.second(distinct);
        fixedResponse(p);
        active=blocks(p);
        same=repeated(p);
        assert(same==!distinct);
        for(int b:active){
            auto lower=linear(p.setup,slice(p.S2,b,1024*128),1024,5);
            put(raw,2*b,lower);
        }
        D=linear(p.setup,p.E,240,2);
    }
    int words() const {return 5*(active.size()-same)*128;}
    P source(const vector<uint32_t>& draws){
        unsigned pos=0;
        for(int b:active){
            if(b==4 && same){
                put(raw,9,slice(raw,3,5*128));
                continue;
            }
            for(int i=0;i<640;i++){
                while(draws.at(pos)>=q)++pos;
                raw[(2*b+1)*640+i]=center(draws.at(pos++));
            }
        }
        assert(pos>=unsigned(words()));
        P t(2400*128), tail(3072*128);
        digits(t,0,raw,16,8,128);
        copy(p.E.begin(),p.E.end(),tail.begin());
        copy(t.begin(),t.end(),tail.begin()+240*128);
        auto y=linear(p.setup,t,2400,2);
        negative(tail,2640*128,y);
        negative(tail,2704*128,D);
        P S3=p.Z;
        auto high=pack(tail);
        S3.insert(S3.end(),high.begin(),high.end());
        return S3;
    }
    void checkActual(const P& S3){
        P td(2400*128);
        digits(td,0,raw,16,8,128);
        for(Z e:{ii,q-ii}){
            root=e;
            for(int r=0;r<8;r++){
                auto js=taps(r);
                auto b=constraints(p,r,js);
                for(int i=0;i<12;i++)assert(append(b,S3,i,js));
                if(r==0||r==5){
                    vector<K> row;
                    for(int j:js)row.push_back(project(td,sourceDigit(r,12,j)));
                    assert(b.insert(row));
                }
            }
        }
    }
};
struct Mask{
    array<int,31> k{},sign{};
};
struct Colex{
    Wide C[129][32]{};
    Colex(){
        C[0][0]=1;
        for(int n=1;n<=128;n++){
            C[n][0]=1;
            for(int i=1;i<=31;i++)C[n][i]=C[n-1][i-1]+C[n-1][i];
        }
        assert(C[128][31]>>98==1);
    }
    Mask unrank(const uint8_t *buf)const{
        __uint128_t x=0;
        for(int i=15;i>=0;i--)x=(x<<8)+buf[i];
        auto signs=uint32_t(x)&0x7fffffffu;
        Wide r=(x>>31)+(Wide(buf[16]&1)<<97);
        int n=127;
        Mask m;
        for(int i=31;i>0;i--){
            while(C[n][i]>r)--n;
            m.k[i-1]=n;
            m.sign[i-1]=(signs>>(i-1))&1?-1:1;
            r-=C[n--][i];
        }
        assert(r==0);
        return m;
    }
} colex;
struct Score {
    Z W=0,low=0,high=0;
    int left=0,right=0;
    bool passed()const{return left>=-528 && right<=495;}
};
Score proposal(const Small& S3,const uint8_t* coins,Small& z){
    fill(z.begin(),z.end(),0);
    for(int b=0;b<12;b++){
        auto m=colex.unrank(coins+17*b);
        for(int j=0;j<512;j++){
            auto a=S3.data()+(b*512+j)*128;
            auto t=z.data()+128*j;
            for(int i=0;i<31;i++){
                auto k=m.k[i],s=m.sign[i];
                for(int l=0;l<128-k;l++)t[l+k]+=s*a[l];
                for(int l=128-k;l<128;l++)t[l+k-128]-=s*a[l];
            }
        }
    }
    Score f;
    for(int i=0;i<512*128;i++){
        Z v=z[i],w=i%4?2:1;
        int low=((v+16)&31)-16;
        int high=(v-low)/32;
        f.W+=w*v*v;
        f.low+=w*low*low;
        f.high+=w*high*high;
        f.left=min(f.left,z[i]);
        f.right=max(f.right,z[i]);
    }
    return f;
}
struct Trace{
    Z energy=0,lo=0,hi=0,worst=0;
    explicit Trace(const P& S3){
        P e(512);
        for(int i=0;i<12;i++){
            P residue(4);
            for(int j=0;j<512*128;j++){
                Z x=S3[i*512*128+j];
                assert(abs(x)<=16);
                residue[j%4]+=x*x;
                e[j/128]+=x*x;
            }
            Z sum=accumulate(residue.begin(),residue.end(),Z(0));
            energy+=sum;
            lo+=31*(2*sum-*max_element(residue.begin(),residue.end()));
            hi+=31*(2*sum-*min_element(residue.begin(),residue.end()));
        }
        worst=*max_element(e.begin(),e.end());
    }
};
