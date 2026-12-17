#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>

using namespace std;
using Word=uint64_t;
using Bits=array<Word,60>;
using Wide=__uint128_t;
static int8_t source[30][1024][128];
static Bits rows[256];
static Word hist[5][3841],weight[8][8][8][8],upper[70001];
constexpr Word scale=1000000000000LL;

void tables() {
    Word v=scale*1000;
    for (auto& x:upper) {
        x=(v+999)/1000;
        v=(v*1000+1000)/1001;
    }
    for (int i=0;i<8;i++) for (int a=0;a<8;a++)
        for (int b=0;b<8;b++) for (int c=0;c<8;c++)
            for (int j=0;j<8;j+=2) {
                int w=32;
                for(int s:{i,a,b,c}) w*=((s+j)%8<2?1:2);
                weight[i][a][b][c]+=w;
            }
}

int count(const Bits& x,const Bits& y) {
    int ret=0;
    for (int j=0;j<60;j++) ret+=__builtin_popcountll(x[j]^y[j]);
    return ret;
}

int prepare(int r) {
    int active=0;
    for(int b=0;b<30;b++) {
        bool live=false;
        for(int l=0;l<2;l++){
            const auto& cell=source[b][r+l*512];
            Word v=0,u=0;
            for(int j=0;j<64;j++){
                v|=Word(cell[(128-j)%128]&1)<<j;
                u|=Word(cell[64-j]&1)<<j;
            }
            live|=bool(u||v);
            for(int j=0;j<128;j++){
                rows[2*j+l][2*b]=v;
                rows[2*j+l][2*b+1]=u;
                Word t=(v<<1)|(u>>63);
                u=(u<<1)|(v>>63);
                v=t;
            }
        }
        active+=live;
    }
    return active;
}

int mass(int i,int j,int k=-1) {
    int sum=0;
    for(int h=0;h<8;h+=2) {
        int a=(i+h)%8<2?1:2,b=(j+h)%8<2?1:2;
        int c=k<0 || (k+h)%8<2?1:2;
        sum+=32*a*b*c;
    }
    return sum;
}

void measure(int r) {
    int active=prepare(r);
    for(auto& v:hist) fill_n(v,3841,0);
    for(int i=0;i<2;i++){
        hist[1][count(rows[i],Bits{})]+=224;
        for(int a=1;a<=128;a++){
            Bits x;
            for(int t=0;t<60;t++) x[t]=rows[i][t]^rows[i+a][t];
            hist[2][count(x,Bits{})]+=mass(i,i+a);
            for(int b=2*a;b<=256-a;b++){
                int j=(i+b)%256;
                hist[3][count(x,rows[j])]+=mass(i,i+a,j);
                Bits y;
                for(int t=0;t<60;t++) y[t]=x[t]^rows[j][t];
                const Word* w=weight[i][(i+a)%8][j%8];
                for(int c=b+a;c<=256-a;c++){
                    int q=(i+c)%256;
                    hist[4][count(y,rows[q])]+=w[q%8];
                }
            }
        }
    }
    cout<<r<<" "<<active;
    Word den=1,fact=1;
    for(int d=1;d<=4;d++) {
        den*=448;
        fact*=d;
        for (int loss:{76,292}) {
            Wide sum=0;
            for(int h=0;h<=3840;h++) {
                int index=max(0,245*h-765*active)*loss/1000;
                sum+=Wide(hist[d][h])*upper[min(70000,index)];
            }
            cout<<" "<<Word((sum*fact+den-1)/den);
        }
    }
    cout<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==2);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    tables();
    for(int r=0;r<512;r++) measure(r);
}
