#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Int=__uint128_t;
constexpr Int unit=Int(1)<<96;
void digit(std::vector<Int>& v,int weight){
    std::vector<Int> a(v.size()+64*weight);
    for(int u=-8;u<8;u++){
        int j=weight*u*u;
        for(auto x:v)a[j++]+=x;
    }
    for(auto& x:a)x/=16;
    v.swap(a);
}
int main(){
    std::vector<Int> v{unit};
    for(int n=1;n<=4;n++){
        for(int i=0;i<128;i++)digit(v,i<32?1:2);
        Int rest=unit;
        for(auto x:v){
            assert(rest>=x);
            rest-=x;
            uint64_t halves[]={uint64_t(rest),uint64_t(rest>>64)};
            std::cout.write(reinterpret_cast<const char*>(halves),sizeof(halves));
        }
        assert(rest<10000000);
    }
}
