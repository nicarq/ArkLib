#include "source.hpp"
using N=__uint128_t;
void printWide(N n){
    if(n>9)printWide(n/10);
    cout<<char(48+n%10);
}
N gram(const Small& v,int start,int end,int groups=12){
    N result=0;
    for(int a=0;a<groups;a++)for(int b=0;b<=a;b++)for(int d=(a==b);d<128;d++){
        array<Z,4> stripes{};
        for(int j=start;j<end;j++){
            auto x=v.data()+(512*a+j)*128;
            auto y=v.data()+(512*b+j)*128;
            for(int i=0;i<d;i++)stripes[i%4]-=x[i]*y[128+i-d];
            for(int i=d;i<128;i++)stripes[i%4]+=x[i]*y[i-d];
        }
        Z sum=accumulate(stripes.begin(),stripes.end(),Z(0));
        for(Z u:stripes){
            Z h=2*sum-u;
            result+=N(h*h)*(a==b?32:64);
        }
    }
    return result;
}
int main(int argc,char**argv){
    assert(argc==3||argc==4);
    Layout law(loadTape(argv[1]),stoi(argv[2]));
    if(argc==4){
        ofstream f(argv[3],ios::binary);
        f.write(reinterpret_cast<const char*>(law.p.Z.data()),law.p.Z.size()*sizeof(Z));
        assert(f);
    }
    P S=law.assemble(law.raw,P(256));
    Small v(S.begin(),S.end());
    P mean=pack(P(128,-1));
    vector<int> fresh(6144);
    for(int b=0;b<12;b++)for(int j=0;j<512;j++){
        int t=image(b,j),index=b*512+j;
        bool variable=t>=0&&t%10>=5&&count(law.active.begin(),law.active.end(),t/10);
        fresh[index]=variable;
        for(int k=0;k<128;k++){
            int& x=v[index*128+k];
            if(variable){assert(x==0);x=mean[k];}
            else if(b==11&&fslot(j))x=0;
            else x*=2;
        }
    }
    cout<<"{\"full\":";
    printWide(gram(v,0,512));
    cout<<",\"other\":";
    printWide(gram(v,0,512,11));
    cout<<",\"part\":";
    auto masked=v;
    for(int i=0;i<12;i++)for(int j=0;j<512;j++)if(!fslot(j)){
        auto at=masked.begin()+(512*i+j)*128;
        fill_n(at,128,0);
    }
    printWide(gram(masked,0,512));
    cout<<",\"columns\":[";
    for(int j=0;j<512;j++){
        if(j)cout<<",";
        cout<<"[";
        for(int b=0;b<12;b++){
            int z=512*b+j;
            if(b)cout<<",";
            cout<<"["<<fresh[z];
            for(int k=0;k<4;k++){
                Z e=0;
                for(int l=k;l<128;l+=4){
                    int x=v[z*128+l];
                    e+=x*x;
                }
                cout<<","<<e;
            }
            cout<<"]";
        }
        cout<<"]";
    }
    cout<<"]}"<<endl;
}
