#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
using namespace std;

int profile(const array<int,20>& b) {
    uint32_t label[60];
    for(int i=0;i<60;i++) label[i]=1u<<(3*b[i/3]+i%3);
    uint32_t two=0,three=0,four=0;
    for(int start:{0,4,5,6,7}) {
        uint32_t a=0,c=0,d=0;
        for(int j=0;j<14;j++) {
            auto mask=label[start+4*j];
            four|=d&mask;
            d|=c&mask;
            c|=a&mask;
            a|=mask;
        }
        two|=c;
        three|=d;
    }
    return 1+(two!=0)+(three!=0)+(four!=0);
}

int main() {
    array<int,20> b{};
    array<int,8> perm{};
    iota(b.begin(),b.begin()+8,0);
    iota(perm.begin(),perm.end(),0);
    array<uint64_t,5> count{};
    do {
        for(int i=13;i<18;i++) for(int j=i+1;j<18;j++) {
            int r=0;
            for(int x=11;x<20;x++) b[x]=x==j?b[i]:perm[r++];
            assert(r==8);
            for(b[8]=4;b[8]<8;b[8]++)
                for(b[9]=0;b[9]<8;b[9]++)
                    for(b[10]=0;b[10]<8;b[10]++) count[profile(b)]++;
        }
    } while(next_permutation(perm.begin(),perm.end()));
    cout<<"Counts for layout multiplicities one to four";
    for(int h=1;h<=4;h++) cout<<" "<<count[h];
    cout<<"\n";
}
