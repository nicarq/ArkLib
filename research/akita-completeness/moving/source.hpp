#pragma once
#include "history.hpp"
struct Layout {
    History p;
    vector<int> active;
    Exposure high;
    P raw=P(300*128),D;
    Layout(const P& tape,bool log=false):p(tape),active(blocks(p)),high(exposure(p,active,log)){
        for(int b:active){
            auto x=linear(p.setup,slice(p.S2,b,1024*128),1024,10);
            for(int i=0;i<10;i++)if(!high.fresh[b*10+i])put(raw,b*10+i,slice(x,i,128));
        }
        D=linear(p.setup,p.E,240,2);
    }
    P assemble(const P& t,const P& y)const{
        assert(y.size()==256 && t.size()==300*128);
        P w(3072*128);
        int k=0;
        store(w,k,p.E);
        digits(w,k,t,16,8,128);
        k+=2400*128;
        auto f=bits(y),h=bits(D);
        store(w,k,f);
        store(w,k,h);
        store(w,k,bits(reduced(formal(p.setup,f,128))));
        store(w,k,bits(reduced(formal(p.setup,h,128))));
        assert(k+3072*128==755712);
        auto v=pack(w);
        P out=p.Z;
        out.insert(out.end(),v.begin(),v.end());
        return out;
    }
};
bool fslot(int j){return (j>=80&&j<144)||(j>=208&&j<240);}
