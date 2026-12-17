#include "rotations.hpp"

static int fee[65],logCost[17],discount[80001];

void readFees(const char* file) {
    ifstream in(file);
    for (int& v:fee) {
        in>>v;
        assert(0<=v && v<=100000);
    }
    for (int& v:logCost) {
        in>>v;
        assert(0<=v && v<=80000);
    }
    assert(in);
    I v=unit*1000;
    for (int& x:discount) {
        x=int(v/1000);
        v=v*999/1000;
    }
}

I phase(const Form& x,int a,const Form& y,int b) {
    int cost[n]={};
    for (int j=0;j<width;j++) {
        int d=abs(a*x[j]+b*y[j]);
        cost[j%n]+=fee[min(d,128-d)];
    }
    return attenuation((190LL*retained(cost,2)+55LL*retained(cost,7))/100000);
}

I momentPair(const Form& x,const Form& y) {
    auto both=[&](int a,int b) {return phase(x,a,y,b)+phase(x,a,y,-b);};
    I main=683*both(1,1)+45*both(2,2)+81*(both(1,3)+both(3,1));
    I third=32*(eliminate<false>(x,y)+eliminate<false>(y,x));
    I rest=27*63*(eliminate<false,4>(x,y)+eliminate<false,4>(y,x));
    return min(1807*unit,(main+1)/2+third+rest);
}

Diagonal scalarMoment(const Form& x) {
    int least=width*4096;
    for (int k=3;k<=64;k++) {
        int s[n]={};
        for (int i=0;i<width;i++) s[i%n]+=square[k][abs(x[i])];
        least=min(least,retained(s,7));
    }
    I norm=0;
    for (int i=0;i<width;i++) norm+=logCost[abs(x[i])];
    I leading=discount[(246*norm+999999)/1000000];
    I second=phase(x,2,x,0),tail=attenuation(I(least)*245/4096);
    I diag=379*unit-213*leading+443*second+1810*tail;
    I saving=26*leading+leading/10-7*second-30*tail;
    return {min(1807*unit,diag),saving};
}

void refined(int r) {
    prepare(current,r);
    I mid=0,gain=0;
    for (int i=0;i<2;i++) for (int j=i;j<2;j++) for (int d=0;d<(i==j?65:n);d++) {
        const auto& x=current[i][0];
        const auto& y=current[j][d];
        I w=(d%4==0 ? 416 : 384)*((i==j && (d==0||d==64))?1:2);
        if (i==j && d==0) {
            auto single=scalarMoment(x);
            mid+=w*single.second;
            gain+=224*single.saving;
        } else {
            mid+=w*momentPair(x,y);
        }
    }
    cout<<r<<" "<<ceiling(mid)<<" "<<max<I>(gain,0)/unit<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==3);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for (const auto& block:source) for (const auto& cell:block)
        for (int v:cell) assert(-16<=v && v<=16);
    tables();
    readFees(argv[2]);
    for (int i=0;i<512;i++) refined(i);
}
