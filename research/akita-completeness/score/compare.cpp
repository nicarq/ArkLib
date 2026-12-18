#include "distance.hpp"
#include <random>

int square4(int x) {
    int t=(x%4+4)%4;
    return t==3 ? 1 : t*t;
}

int square8(int x) {
    int t=(x%8+8)%8;
    return min(t*t,(8-t)*(8-t));
}

int main() {
    mt19937 rng(719);
    int strict=0;
    for(int test=0;test<24;test++) {
        Form x{},y{},z{};
        for(Form* a : {&x,&y,&z})
            for(auto& v:*a) v=int(rng()%33)-16;
        if(test%4==0) y=x;
        if(test%4==1) z.fill(0);
        if(test%4==2) for(auto& v:x) v*=2;
        encode(0,x);
        encode(1,y);
        encode(2,z);
        int best=width*16,full=width*16;
        for(int a=1;a<=7;a++) for(int b=1;b<=7;b++) for(int c=1;c<=7;c++) {
            int exact=0,four=0;
            for(int i=0;i<width;i++) {
                int sum=a*x[i]+b*y[i]+c*z[i];
                exact+=square8(sum);
                four+=square4(sum);
            }
            if(a==1 && b<4 && c<4) best=min(best,four);
            if(a==2 && b==2 && c==2) best=min(best,four);
            full=min(full,exact);
        }
        assert(distance(0,1,2)==best);
        int bound=width*16;
        for(int i=0;i<3;i++) {
            int j=(i+1)%3,k=(i+2)%3;
            bound=min({bound,distance(i,256,256),distance(i,j,256),distance(i,j,k)});
        }
        assert(bound<=full);
        strict+=bound<full;
    }
    assert(strict>0);
    cout<<"24 direct frequency enumerations, strict lower bounds "<<strict<<"\n";
}
