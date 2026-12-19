#include "first.hpp"

I shiftedFloor(const array<I,n>& values,int gap) {
    I sum=0, window=0;
    for(int i=0;i<n;++i) {
        sum+=values[i];
        if(i<gap) window+=values[i];
    }
    I high=window;
    for(int i=gap;i<n+gap-1;++i) {
        window+=values[i%n]-values[i-gap];
        high=max(high,window);
    }
    return sum-high;
}

struct Record {
    I pairs=0;
    I matched=0;
    I least=INT64_MAX;
    void include(const Form& x,const Form& y,int sign,I weight) {
        array<I,n> values{};
        for(int k=0;k<width;++k) {
            int u=x[k],v=sign*y[k];
            int a=(u+v)*(u+v);
            values[k%n]+=400000LL*(a+4*u*v)-1000LL*a*a;
        }
        I score=190*shiftedFloor(values,2)+55*shiftedFloor(values,7);
        least=min(least,score);
        matched+=weight*attenuation(max<I>(0,score)/unit);
        pairs+=weight*phase(x,2,y,2*sign);
    }
};

Record bound(int r) {
    prepare(current,r);
    Record row;
    for(int i=0;i<2;++i) for(int j=i;j<2;++j) {
        for(int lag=0;lag<(i==j?65:n);++lag) {
            const Form& x=current[i][0];
            const Form& y=current[j][lag];
            I w=lag%4==0 ? 416 : 384;
            if(i==j&&(lag==0||lag==64)) w/=2;
            row.include(x,y,1,w);
            if(i!=j||lag!=0) row.include(x,y,-1,w);
        }
    }
    return row;
}

int main(int argc,char** argv) {
    assert(argc==3);
    ifstream in(argv[1],ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in&&in.peek()==EOF);
    for(const auto& block:source) for(const auto& cell:block)
        for(int v:cell) assert(-16<=v&&v<=16);
    tables();
    readFees(argv[2]);
    for(int r=0;r<512;++r) {
        auto row=bound(r);
        cout<<r<<" "<<row.pairs<<" "<<row.matched<<" "<<row.least<<"\n";
    }
}
