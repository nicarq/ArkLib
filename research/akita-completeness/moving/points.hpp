#pragma once
#include "../law/response.hpp"
namespace Opening {
struct Entry {int b,k,s;};
struct Root {
    vector<Entry> entries;
    vector<int> blocks;
    set<int> occupied,strict;
    Root(){
        ifstream f("root");
        assert(f);
        Entry a;
        set<pair<int,int>> seen;
        while(f>>a.b>>a.k>>a.s){
            assert(0<=a.b&&a.b<1024&&0<=a.k&&a.k<2560&&abs(a.s)==1);
            assert(seen.insert({a.b,a.k}).second);
            if(count(blocks.begin(),blocks.end(),a.b)==0)blocks.push_back(a.b);
            entries.push_back(a);
            occupied.insert(a.k);
            strict.insert(a.k);
            for(int j=0;j<11;j++){
                occupied.insert(11*(a.b%128)+j);
                occupied.insert((11*a.b+j)/8);
                strict.insert((11*a.b+j)/8);
            }
        }
        assert(f.eof()&&entries.size()==56);
    }
};
using Ext=array<Z,4>;
constexpr Ext one={1,0,0,0};
Ext plusE(Ext x,const Ext& y){
    for(int j=0;j<4;j++)x[j]=center(x[j]+y[j]);
    return x;
}
Ext scale(Ext x,Z a){
    for(auto& v:x)v=center(Wide(v)*a);
    return x;
}
Ext mul(const Ext& x,const Ext& y){
    array<Wide,4> z{};
    for(int i=0;i<4;i++)if(x[i])for(int j=0;j<4;j++)if(y[j]){
        Wide v=Wide(x[i])*y[j];
        if(!i||!j)z[i+j]+=v;
        else{
            z[abs(i-j)]+=i==j?2*v:v;
            if(i+j<4)z[i+j]+=v;
            if(i+j>4)z[8-i-j]-=v;
        }
    }
    return {center(z[0]),center(z[1]),center(z[2]),center(z[3])};
}
struct Coins {
    array<Ext,100> coords{};
    Coins(){
        ifstream f("points",ios::binary);
        for(auto& v:coords)for(auto& x:v){
            uint32_t t;
            f.read(reinterpret_cast<char*>(&t),sizeof(t));
            assert(f&&t<q);
            x=center(t);
        }
        assert(f.peek()==EOF);
    }
    vector<Ext> eq(int start,int n) const {
        vector<Ext> w={one};
        for(int i=start;i<start+n;i++){
            int count=w.size();
            w.resize(count*2);
            for(int j=0;j<count;j++){
                w[count+j]=mul(w[j],coords.at(i));
                w[j]=plusE(w[j],scale(w[count+j],-1));
            }
        }
        return w;
    }
    P rootPartials(const Root& input) const {
        auto weights=eq(11,9);
        auto a=eq(0,5)[0];
        P p(1024*256);
        for(auto [b,k,s]:input.entries){
            Ext v=scale(mul(weights[k/5],a),s*(Z(1)<<(7*(k%5))));
            for(int i=0;i<4;i++)p[b*256+64*i]=center(p[b*256+64*i]+v[i]);
        }
        return p;
    }
    P nextPartials(const Prefix& p) const {
        auto w=eq(30+11,8),a=eq(30,4);
        P out(110*512);
        for(int b=0;b<110;b++)for(auto& [h,x]:p.S[b]){
            for(int i=0;i<16;i++){
                auto weight=mul(w[h],a[i]);
                for(int j=0;j<128;j++)if(x[16*j+i]){
                    auto val=scale(weight,x[16*j+i]);
                    for(int t=0;t<4;t++){
                        int index=b*512+128*t+j;
                        out[index]=center(out[index]+val[t]);
                    }
                }
            }
        }
        return out;
    }
    P tracePartials(const P& x) const {
        auto w=eq(80+5,10);
        P out(30*128);
        for(int b=0;b<30;b++){
            array<Wide,128> sum{};
            for(int h=0;h<1024;h++){
                const Z* a=x.data()+(b*1024+h)*128;
                for(int i=0;i<128;i++)if(a[i]){
                    sum[i]+=Wide(a[i])*w[h][0];
                    for(int k=1;k<4;k++)for(int s:{-1,1}){
                        int l=i+s*16*k;
                        sum[(l+128)%128]+=Wide(a[i])*w[h][k]*(l<0||l>=128?-1:1);
                    }
                }
            }
            for(int i=0;i<128;i++)out[128*b+i]=center(sum[i]);
        }
        return out;
    }
};
}
