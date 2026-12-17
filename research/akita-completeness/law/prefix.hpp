#pragma once
#include "field.hpp"
const array<int,6> live={327,492,703,891,1010,359};
const vector<vector<int>> freeSlots={
 {4,17,21,25,29}, {35,49,53,57,61}, {67,81,85,89,93}, {99,113,117,121,125},
 {130,152,154,156,158}, {162,163,177,178,179,180}, {195,213,216,218,221}, {227,248,250,252,254}
};
const array<int,5> cuts={0,27,55,82,110};
const array<int,4> correction={33,37,41,43};

void digits(P& dst,int offset,const P& p,int radix,int count,int width){
    assert(int(p.size())%width==0 && offset+count*int(p.size())<=int(dst.size()));
    for(int j=0;j<int(p.size());j++){
        Z x=center(p[j]);
        if(radix==16 && count==8 && x>7*((Z(1)<<32)-1)/15)x-=q;
        int k=offset+j/width*width*count+j%width;
        for(int d=0;d<count;d++){
            Z v=(x+radix/2)&(radix-1);
            dst[k+d*width]=v-radix/2;
            x=(x-(v-radix/2))/radix;
        }
        assert(!x);
    }
}
void negative(P& out,int offset,const P& p){
    assert(offset+32*int(p.size())<=int(out.size()));
    for(int i=0;i<int(p.size());i++){
        U x=mod(-p[i]);
        for(int j=0;j<32;j++)out[offset+j*p.size()+i]=-Z((x>>j)&1);
    }
}
P pack(const P& x){
    assert(x.size()%128==0);
    P y(x.size());
    for(int i=0;i<int(x.size());i+=128) for(int k=0;k<16;k++){
        y[i+k]=x[i+4*k];
        y[i+k+64]=x[i+4*k+64];
        for(int j=1;j<=3;j++){
            Z a=x[i+4*k+j],b=x[i+4*k+64+4-j];
            y[i+k+16*j]=a+b;
            y[i+k+64+16*(4-j)]=b-a;
        }
    }
    return y;
}
P convolution(const P& x,const P& y){
    P z(x.size()*2);
    accumulateProduct(z,x,y);
    return reduced(z);
}
P earlyInput(){
    P a(2048);
    for(int i=0;i<41;i++)a[32*i]=i<31?1:2;
    return a;
}
P solve(vector<P> m) {
    int n=m.size();
    for(int i=0;i<n;i++){
        int j=i;
        while(j<n&&!m[j][i])++j;
        assert(j<n);
        swap(m[i],m[j]);
        Z v=inv(m[i][i]);
        for(int k=i;k<=n;k++)m[i][k]=mult(m[i][k],v);
        for(int r=i+1;r<n;r++)if(m[r][i]) {
            Z t=m[r][i];
            for(int k=i;k<=n;k++)m[r][k]=minusq(m[r][k],mult(t,m[i][k]));
        }
    }
    P x(n);
    for(int i=n-1;i>=0;i--){
        Z s=m[i][n];
        for(int j=i+1;j<n;j++)s=minusq(s,mult(m[i][j],x[j]));
        x[i]=s;
    }
    for(auto &v:x)v=center(v);
    return x;
}
P inverseEarly() {
    auto a=earlyInput();
    vector<P> m(64,P(65));
    for(int i=0;i<64;i++)for(int j=0;j<64;j++)
        m[i][j]=mod((i<j?-1:1)*a[((i-j+64)%64)*32]);
    m[0][64]=1;
    P u=solve(m),r(2048);
    for(int i=0;i<64;i++)r[32*i]=u[i];
    P unit=convolution(a,r);
    assert(unit[0]==1);
    unit[0]=0;
    assert(zero(unit));
    return r;
}
struct Prefix{
    P setup=P(640*2048),T=P(110*2048),td=P(110*2048*8);
    P S2=P(30*1024*128),Z=P(6*512*128),E=P(240*128);
    vector<vector<pair<int,P>>> S=vector<vector<pair<int,P>>>(110);
    array<int,6> rootIndices{};
    P earlier=P(6*2048);
    mt19937_64 g;
    P randomPoly(){
        P r(2048);
        for(auto& x:r)x=center(g()%q);
        return r;
    }
    P B(int sliceId)const{
        P out(512);
        for(int j=0;j<(cuts[sliceId+1]-cuts[sliceId])*64;j++){
            auto x=slice(td,cuts[sliceId]*64+j,256);
            if(!zero(x))accumulateProduct(out,x,slice(setup,j,256));
        }
        return out;
    }
    void maskB(){
        vector<P> m(1024,P(1025));
        for(int k=0;k<4;k++){
            auto b=reduced(B(k));
            for(int l=0;l<256;l++)m[k*256+l][1024]=mod(-b[l]);
            for(int s=0;s<4;s++) {
                int h=correction[s];
                assert(zero(slice(setup,h,2048)));
                auto x=slice(td,cuts[k]*64+h*8,256);
                for(int i=0;i<256;i++)for(int j=0;j<256;j++)
                    m[k*256+i][s*256+j]=mod((i<j?-1:1)*x[(i+256-j)%256]);
            }
        }
        auto answers=solve(std::move(m));
        for(int s=0;s<4;s++)put(setup,correction[s]*8,slice(answers,s,256));
        for(int k=0;k<4;k++)assert(zero(reduced(B(k))));
    }
    void material(int seed) {
        g.seed(seed);
        P c=earlyInput(),u=inverseEarly();
        for(int r=4;r<=59;r++){
            rootIndices[(r-4)%6]=43*r;
            S[r].emplace_back(2*r,c);
        }
        for(int b:live){
            auto x=randomPoly();
            for(int j=0;j<256;j++)x[j]=(j==0);
            put(earlier,int(find(live.begin(),live.end(),b)-live.begin()),x);
            P z(11*2048);
            digits(z,0,x,8,11,256);
            int i=16768+11*b;
            for(int t=0;t<11;t++)S[i/256].emplace_back(i%256+t,slice(z,t,2048));
        }
        for(int r=4;r<110;r++)if(!S[r].empty())put(T,r,randomPoly());
        for(auto& hs:freeSlots)for(int h:hs)for(int s=0;s<4;s++){
            int r=cuts[s]+h/8;
            if(r<cuts[s+1])put(T,8*r+h%8,P(256));
        }
        for(int r=4;r<60;r++)put(setup,2*r,convolution(u,slice(T,r,2048)));
        for(int r:{79,80,86,95,103,108}){
            int pivot=S[r][0].first;
            assert(S[r][0].second[0]==1);
            assert(count(S[r][0].second.begin(),S[r][0].second.end(),0)==2047);
            P x=slice(T,r,2048);
            for(auto& [j,a]:S[r])if(j!=pivot){
                auto m=convolution(a,slice(setup,j,2048));
                for(int k=0;k<2048;k++)x[k]=center(x[k]-m[k]);
            }
            put(setup,pivot,x);
        }
        digits(td,0,T,16,8,256);
        maskB();
        for(int h=4;h<=59;h++)if(43*h<640)assert(zero(slice(setup,43*h,2048)));
        for(int r=0;r<110;r++){
            P t(4096);
            for(auto& [j,a]:S[r])accumulateProduct(t,a,slice(setup,j,2048));
            assert(reduced(t)==slice(T,r,2048));
        }
    }
    void second(bool distinct){
        P z(256*2048),c(2048),aq(4096);
        for(int i=0;i<31;i++)c[i*16]=1;
        for(int r=0;r<110;r++)if(!S[r].empty()){
            c[16*8]=distinct&&r==12?-1:1;
            for(auto& [j,a]:S[r]){
                P v=convolution(c,a);
                for(int k=0;k<2048;k++)z[j*2048+k]+=v[k];
            }
            accumulateProduct(aq,c,slice(T,r,2048));
        }
        for(int j=0;j<256;j++){
            P x=slice(z,j,2048);
            if(!zero(x))accumulateProduct(aq,x,slice(setup,j,2048),-1);
        }
        assert(zero(reduced(aq)));
        assert(zero(slice(z,0,2048)));
        digits(S2,0,z,16,3,2048);
        assert(15808*128+td.size()==(29*1024+192)*128);
        copy(td.begin(),td.end(),S2.begin()+15808*128);
        digits(S2,(29*1024+224)*128,slice(aq,1,2048),16,8,2048);
        for(int s=0;s<4;s++)digits(S2,(29*1024+352+16*s)*128,slice(B(s),1,256),16,8,256);
        S2=pack(S2);
        for(int b=0;b<30;b++)digits(E,b*8*128,slice(S2,b*1024,128),16,8,128);
        check();
    }
    void check() const {
        assert(zero(slice(setup,0,4*2048)));
        for(auto& hs:freeSlots)for(int h:hs){
            assert(h>=4 && !(h>=8&&h<=118&&h%2==0) && h%43);
            assert((h%32<5 || h%32>=17));
            for(auto& row:S)for(auto& v:row)assert(v.first!=h);
            for(int s=0;s<4;s++)if(h/8<cuts[s+1]-cuts[s])
                assert(zero(slice(td,cuts[s]*8+h,2048)));
        }
    }
};
