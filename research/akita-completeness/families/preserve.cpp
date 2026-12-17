#include "directions.hpp"
using namespace Earlier;

P product(const P& delta,const P& x,int n){
    P out(2*n);
    int count=min(delta.size(),x.size())/n;
    for(int j=0;j<count;j++){
        auto a=slice(delta,j,n);
        if(!zero(a))accumulateProduct(out,a,slice(x,j,n));
    }
    return out;
}

P rowValues(const History& p) {
    P last(256*2048);
    for(int r=0;r<110;r++){
        P slots(256*2048);
        set<int> seen;
        for(auto& [h,x]:p.S[r]){
            assert(seen.insert(h).second);
            put(slots,h,x);
        }
        if(r==109){last=std::move(slots);continue;}
        for(int i=0;i<channels;i+=16){
            auto h=rectangle(i);
            for(int j=0;j<2048;j++)
                assert(slots[2048*h[0]+j]+slots[2048*h[3]+j]==
                    slots[2048*h[1]+j]+slots[2048*h[2]+j]);
        }
    }
    return last;
}

void verifyDirections(const History& p,const vector<Words>& basis) {
    auto last=rowValues(p);
    vector<P> parts;
    for(int s=0;s<4;s++)
        parts.emplace_back(p.td.begin()+cuts[s]*64*256,p.td.begin()+cuts[s+1]*64*256);
    for(auto& v:basis){
        auto delta=lowValues(v,0);
        assert(zero(product(delta,p.f0,128)));
        assert(zero(product(delta,p.resp,2048)));
        assert(zero(reduced(product(delta,last,2048))));
        for(const auto& b:parts)assert(zero(product(delta,b,256)));
        assert(zero(product(delta,p.open1,256)));
    }
}

void addPaired(P& tape,int h,int gap,const P& delta){
    assert(h+gap<1408);
    for(int k=0;k<2048;k++){
        auto& a=tape[h*2048+k];
        auto& b=tape[(h+gap)*2048+k];
        a=center(a+delta[k]);
        b=center(b-delta[k]);
    }
}

void replay(const History& p,P tape,int count,const vector<Words>& basis) {
    mt19937_64 rng(880440);
    P delta(256*2048);
    for(int t=0;t<samples;t++){
        auto d=lowValues(basis[t],t%shifts);
        Z factor=center(rng()%q);
        for(size_t i=0;i<delta.size();i++)if(d[i])delta[i]=center(delta[i]+Wide(d[i])*factor);
    }
    for(int h=16;h<256;h++)addPaired(tape,h,880,slice(delta,h,2048));
    for(int h=256;h<640;h++){
        P v(2048);
        for(auto& x:v)x=center(rng()%q);
        addPaired(tape,h,440,v);
    }
    History other(tape);
    repeatBlocks(other,tape,count);
    assert(p.S==other.S&&p.T==other.T&&p.resp==other.resp);
    assert(p.f0==other.f0&&p.f1==other.f1&&p.d0==other.d0&&p.d1==other.d1);
    assert(p.S2==other.S2&&p.Z==other.Z&&p.E==other.E);
    for(int b=0;b<30;b++){
        auto s=slice(p.S2,b,1024*128);
        auto x=linear(p.setup,s,1024,10),y=linear(other.setup,s,1024,10);
        for(int a=0;a<10;a++)assert(slice(x,a,128)!=slice(y,a,128));
    }
}

int main(int argc,char**argv) {
    assert(argc==2);
    string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    int count=patterns(name);
    repeatBlocks(p,tape,count);
    dumpSource(p,name+".verified");
    independentRows(p,name);
    auto basis=Earlier::read(name+".directions");
    verifyDirections(p,basis);
    replay(p,tape,count,basis);
    cout<<name<<" verified "<<basis.size()<<" directions and changed all 300 images"<<endl;
}
