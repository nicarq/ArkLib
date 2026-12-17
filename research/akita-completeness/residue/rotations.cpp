#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

using namespace std;
using I = int64_t;
constexpr int n=128, blocks=30, width=blocks*n;
constexpr I unit=1000000000;
using Form = array<int8_t,width>;
using Pair = array<array<Form,n>,2>;

static int8_t source[blocks][1024][n];
static Pair current,neighbor;
static int upper[40001],lower[245761],square[65][33];

void tables() {
    I v=unit*1000;
    for (auto& x:upper) {
        x=int((v+999)/1000);
        v=(v*1000+1000)/1001;
    }
    v=unit*1000;
    for (auto& x:lower) {
        x=int(v/1000);
        v=v*99969/100000;
    }
    for (int k=1;k<=64;k++) for (int a=0;a<=32;a++) {
        int d=(k*a+64)%128-64;
        square[k][a]=d*d;
    }
}

I attenuation(I mills) {
    assert(mills>=0);
    return upper[min<I>(mills,40000)];
}

int retained(const int* s,int gap=14) {
    int m=0;
    for (int i=0;i<gap;i++) m+=s[i];
    int hi=m,sum=m;
    for (int i=gap;i<n+gap;i++) {
        m+=s[i%n]-s[i-gap];
        hi=max(hi,m);
        if (i<n) sum+=s[i];
    }
    return sum-hi;
}

I smallFrequency(int a,int b,const Form& x,const Form& y) {
    int s[n]={};
    for (int t=0;t<width;t++) {
        int v=a*x[t]+b*y[t];
        s[t%n]+=v*v;
    }
    int h=abs(a)+abs(b);
    I total=239LL*retained(s);
    if (h==2) total=190LL*retained(s,2)+49LL*retained(s);
    int rate=h==2 ? 285 : (h==3 ? 266 : 244);
    return attenuation(total*rate/1000000);
}

template<bool Low>
I eliminate(const Form& x,const Form& y) {
    int hist[8][33]={};
    for (int i=0;i<8;i++) {
        int last[17];
        fill_n(last,17,-1);
        for (int b=0;b<blocks;b++) for (int k=16*i;k<16*i+16;k++) {
            int j=b*n+k,v=y[j],u=x[j],a=abs(v);
            if (!a) hist[i][abs(u)]+=2;
            else if (last[a]<0) last[a]=j;
            else {
                int r=last[a];
                hist[i][abs(u-(y[r]==v ? x[r] : -x[r]))]++;
                last[a]=-1;
            }
        }
    }
    int least=2*width*4096;
    for (int k=Low?16:3;k<=64;k+=Low?16:1) {
        int s[8],sum=0,hi=0;
        for (int i=0;i<8;i++) {
            int v=0;
            for (int j=1;j<=32;j++) v+=hist[i][j]*square[k][j];
            sum+=v;
            s[i]=v;
        }
        for (int i=0;i<8;i++) hi=max(hi,s[i]+s[(i+1)%8]);
        least=min(least,sum-hi);
    }
    return attenuation(I(least)*239/8192);
}

I middlePair(const Form& x,const Form& y) {
    I s=0;
    for (int a=1;a<=2;a++) for (int b=1;b<=2;b++) {
        I f=(a==1 ? 27 : 7)*(b==1 ? 27 : 7);
        s+=f*(smallFrequency(a,b,x,y)+smallFrequency(a,-b,x,y));
    }
    return min(1807*unit,(s+1)/2+30*63*(eliminate<false>(x,y)+eliminate<false>(y,x)));
}

int dot(const Form& x,const Form& y) {
    int s=0;
    for (int i=0;i<width;i++) s+=x[i]*y[i];
    return s;
}

int odd(const Form& x,const Form& y) {
    int s[n]={};
    for (int i=0;i<width;i++) s[i%n]+=(x[i]^y[i])&1;
    return retained(s);
}

I lowPair(const Form& x,const Form& y,int count) {
    int h=min(count,odd(x,y));
    I crude=1764*attenuation(h*18);
    if (h>=720) return crude;
    static constexpr int amp[8]={0,14,4,3,2,3,4,14};
    static constexpr int fee[8]={0,76,292,617,1000,617,292,76};
    int hist[8][64]={};
    for (int i=0;i<width;i++) hist[(i%n)/16][8*(x[i]&7)+(y[i]&7)]++;
    I total=0;
    for (int a=1;a<=7;a++) for (int b=1;b<=7;b++) {
        int cost[64];
        for (int k=0;k<64;k++) cost[k]=fee[(a*(k/8)+b*(k%8))%8];
        int s[8],sum=0,hi=0;
        for (int t=0;t<8;t++) {
            int v=0;
            for (int k=0;k<64;k++) v+=hist[t][k]*cost[k];
            sum+=v;
            s[t]=v;
        }
        for (int i=0;i<8;i++) hi=max(hi,s[i]+s[(i+1)%8]);
        total+=amp[a]*amp[b]*attenuation(I(sum-hi)*239/1000);
    }
    return min(crude,total);
}

struct Diagonal {
    I second;
    I saving;
};

Diagonal middleDiagonal(const Form& x) {
    int least=width*4096,tail=least;
    for (int k=1;k<=64;k++) {
        int s[n]={};
        for (int i=0;i<width;i++) s[i%n]+=square[k][abs(x[i])];
        int d=retained(s);
        least=min(least,d);
        if (k>=2) tail=min(tail,d);
    }
    I second=min(1807*unit,379*unit+3969*attenuation(I(least)*239/4096));
    I saving=26LL*lower[(dot(x,x)+3)/4]-37*attenuation(I(tail)*239/4096);
    return {second,saving};
}

I prepare(Pair& pair,int r) {
    I tmax=0;
    for (int b=0;b<blocks;b++) {
        I v[4]={};
        for (int i=0;i<2;i++) {
            const auto& cell=source[b][r+512*i];
            for (int j=0;j<n;j++) v[j%4]+=cell[j]*cell[j];
            for (int d=0;d<n;d++) for (int k=0;k<n;k++)
                pair[i][d][b*n+k]=int8_t((d<k?-1:1)*cell[(d-k+n)%n]);
        }
        tmax+=31*(2*(v[0]+v[1]+v[2]+v[3])-*min_element(v,v+4));
    }
    return tmax;
}

I ceiling(I x) {
    assert(x>=0);
    return (x+unit-1)/unit;
}

void evaluate(int r,bool spectral) {
    I tmax=prepare(current,r);
    Form zero{};
    int odds[2]={odd(current[0][0],zero),odd(current[1][0],zero)};
    I tr2=0,lo=0,mid=0,gain=0,cross=0;
    I lowBias=224*42*(attenuation(odds[0]*18)+attenuation(odds[1]*18));
    for (int i=0;i<2;i++) for (int j=i;j<2;j++) for (int d=0;d<(i==j?65:n);d++) {
        const auto& x=current[i][0];
        const auto& y=current[j][d];
        I w=(d%4==0 ? 416 : 384)*((i==j && (d==0||d==64))?1:2);
        I product=dot(x,y);
        tr2+=w*product*product;
        if (i==j && d==0) {
            lo+=w*min(1764*unit,420*unit+1764*attenuation(odds[i]*18));
            if (spectral) {
                auto diag=middleDiagonal(x);
                mid+=w*diag.second;
                gain+=224*diag.saving;
            }
        } else {
            lo+=w*lowPair(x,y,min(odds[i],odds[j]));
            if (spectral) mid+=w*middlePair(x,y);
        }
    }
    if (spectral) {
        int rLow=(r+171)%512;
        assert((3*rLow)%512==(3*r+1)%512);
        prepare(neighbor,rLow);
        for (int i=0;i<2;i++) for (int j=0;j<2;j++) for (int d=0;d<n;d++) {
            I w=d%4==0 ? 416 : 384;
            cross+=w*42*63*eliminate<true>(neighbor[i][0],current[j][d]);
        }
    }
    cout<<r<<" "<<tmax<<" "<<(tr2+7)/8<<" "<<ceiling(lo)<<" "<<ceiling(lowBias)
        <<" "<<ceiling(mid)<<" "<<max<I>(gain,0)/unit<<" "<<ceiling(cross)<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==3);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for (const auto& block:source) for (const auto& cell:block)
        for (int v:cell) assert(-16<=v && v<=16);
    tables();
    string method=argv[2];
    assert(method=="residue" || method=="raw");
    for (int r=0;r<512;r++) evaluate(r,method=="residue");
}
