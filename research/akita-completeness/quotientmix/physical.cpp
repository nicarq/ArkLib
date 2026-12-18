#include "model/moving/history.hpp"

void checkPivots(const History& h) {
    for(int x=1;x<=10;x++) {
        assert(h.S[x].size()==1);
        const auto& [j,m]=h.S[x][0];
        assert(j==90+2*x && m==h.mask(0,1023) && !zero(m));
        for(Z s:{ii,q-ii}) {
            bool active=false;
            for(int i=0;i<1024;i++)
                active|=mod(m[i]+s*m[1024+i])!=0;
            assert(active);
        }
    }
}

P localImage(const P& src,const P& tape,int a) {
    P out(256);
    for(int j=0;j<1024;j++) {
        auto x=slice(src,j,128);
        if(!zero(x)) accumulateProduct(out,x,slice(tape,1024*a+j,128));
    }
    return reduced(out);
}

P seedImage(const P& high,const P& tape,int a) {
    P out(256);
    for(int j=0;j<16;j++)
        accumulateProduct(out,slice(high,j,128),slice(tape,1024*a+16*25+j,128));
    return reduced(out);
}

P packedHigh(const P& product) {
    assert(product.size()==512 && product.back()==0);
    P v(2048);
    digits(v,0,slice(product,1,256),16,8,256);
    for(int j=0;j<256;j++) {
        Wide r=0;
        for(int i=7;i>=0;i--) r=16*r+v[256*i+j];
        assert(center(r)==product[256+j]);
    }
    return pack(v);
}

int main() {
    History h(loadTape("fixture"));
    checkPivots(h);
    auto src=slice(h.S2,29,1024*128);
    auto product=h.B(3);
    auto high=packedHigh(product);
    assert(high==slice(src,25,2048));
    for(int j=53;j<64;j++) assert(zero(slice(src,j,2048)));
    for(int a=0;a<4;a++) {
        auto orig=localImage(src,h.setup,a);
        auto old=seedImage(high,h.setup,a);
        for(int j:{0,63,64,127,128,191,192,254}) {
            P changed=product;
            for(int k:{j,j+256}) changed[k]=center(changed[k]+1);
            assert(reduced(changed)==reduced(product));
            P actual=src;
            auto value=packedHigh(changed);
            put(actual,25,value);
            auto next=localImage(actual,h.setup,a);
            auto now=seedImage(value,h.setup,a);
            assert(orig!=next);
            for(int i=0;i<128;i++)
                assert(center(next[i]-orig[i])==center(now[i]-old[i]));
        }
    }
    cout<<"Two signs, ten pivots, all 256 quotient words and 32 changes at fixed reduction checked\n";
}
