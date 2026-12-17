#include "first.hpp"

I retainedSigned(const I* s,int gap) {
    I sum=0;
    for(int i=0;i<n;i++) sum+=s[i];
    I dropped=0;
    for(int i=0;i<gap;i++) dropped+=s[i];
    I most=dropped;
    for(int i=gap;i<n+gap;i++) {
        dropped+=s[i%n]-s[i-gap];
        most=max(most,dropped);
    }
    return sum-most;
}

I weighted(const I* s) {
    return 190*retainedSigned(s,2)+55*retainedSigned(s,7);
}

struct Bounds {
    I linear=0,matching=0,rest=0;
    I minMatch=INT64_MAX,coherence=0,energy=0;
};

void terms(const Form& x,const Form& y,I weight,int sign,bool diagonal,Bounds& out) {
    I cost[n]={},negative[n]={};
    for(int i=0;i<width;i++){
        int u=x[i],v=sign*y[i];
        I squareSum=(u+v)*(u+v);
        cost[i%n]+=301000*(squareSum+4*u*v)-120*squareSum*squareSum;
        negative[i%n]-=u*v;
    }
    I value=weighted(cost);
    out.minMatch=min(out.minMatch,value);
    out.matching+=weight*attenuation(max<I>(0,value)/unit);
    out.linear+=weight*phase(x,1,y,sign);
    if(!diagonal) out.coherence=max(out.coherence,-weighted(negative));
}

I remainderDiagonal(const Form& x) {
    int least=width*4096;
    for(int k=3;k<=64;k++){
        int s[n]={};
        for(int i=0;i<width;i++) s[i%n]+=square[k][abs(x[i])];
        least=min(least,retained(s,7));
    }
    return min(282*unit,38*unit+23*phase(x,2,x,0)+466*attenuation(I(least)*245/4096));
}

I remainderPair(const Form& x,const Form& y) {
    auto both=[&](int a,int b){return phase(x,a,y,b)+phase(x,a,y,-b);};
    I main=45*both(2,2)+21*(both(2,3)+both(3,2))+10*both(3,3);
    I fourth=22*(eliminate<false,4>(x,y)+eliminate<false,4>(y,x));
    I tail=25*37*(eliminate<false,5>(x,y)+eliminate<false,5>(y,x));
    return min(282*unit,(main+1)/2+fourth+tail);
}

int residueSquare(int t) {
    int a=(t+4)&7;
    return (a-4)*(a-4);
}

I singleLow(const Form& x) {
    I least=INT64_MAX;
    for(int k=1;k<=4;k++){
        I cost[n]={};
        for(int j=0;j<width;j++) cost[j%n]+=residueSquare(k*x[j]);
        least=min(least,weighted(cost));
    }
    return least;
}

int pairLow(const Form& x,const Form& y) {
    int hist[64]={};
    for(int i=0;i<width;i++) hist[8*(x[i]&7)+(y[i]&7)]++;
    int least=width*16;
    for(int k=1;k<=4;k++) for(int l=1;l<=7;l++){
        int s=0;
        for(int j=0;j<64;j++) s+=hist[j]*residueSquare(k*(j/8)+l*(j%8));
        least=min(least,s);
    }
    return least;
}

void evaluateHarmonic(int r) {
    prepare(current,r);
    prepare(neighbor,(r+171)%512);
    Bounds out;
    I one=INT64_MAX;
    int two=width*16,active=0;
    for(int b=0;b<blocks;b++){
        int mask=0;
        for(int i=0;i<2;i++) for(int j=0;j<n;j++) mask|=neighbor[i][0][b*n+j];
        active+=((mask&7)!=0);
    }
    for(int i=0;i<2;i++){
        one=min(one,singleLow(neighbor[i][0]));
        for(int j=i;j<2;j++) for(int d=0;d<(i==j ? 65 : n);d++){
            const auto& x=current[i][0];
            const auto& y=current[j][d];
            bool diagonal=i==j && d==0;
            I weight=(d%4==0 ? 416 : 384)*((diagonal || (i==j && d==64)) ? 1 : 2);
            terms(x,y,weight/2,1,diagonal,out);
            if(diagonal){
                out.energy=max(out.energy,245LL*dot(x,x));
                out.rest+=weight*remainderDiagonal(x);
            } else {
                terms(x,y,weight/2,-1,false,out);
                out.rest+=weight*remainderPair(x,y);
                two=min(two,pairLow(neighbor[i][0],neighbor[j][d]));
            }
        }
    }
    I pairBound=min<I>(one,max(0,245*two-16*765*active));
    cout<<r<<" "<<out.linear<<" "<<out.matching<<" "<<out.minMatch<<" "<<ceiling(out.rest)
        <<" "<<out.energy<<" "<<out.coherence<<" "<<256*one<<" "<<256*pairBound<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==3);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for(const auto& block:source) for(const auto& cell:block)
        for(int v:cell) assert(-16<=v && v<=16);
    tables();
    readFees(argv[2]);
    for(int r=0;r<512;r++) evaluateHarmonic(r);
}
