#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

using Weight = std::uint64_t;
constexpr int terms = 12*31;
constexpr int height = 16;
constexpr int width = terms*height;
constexpr int history = height*height+1;
constexpr Weight unit = Weight{1}<<60;

alignas(64) Weight table[height+1][history][width+2*height];
std::array<Weight,terms+1> atom{};

void initializeAtoms() {
    atom[0] = unit;
    for (int i=1;i<=terms;i++) {
        auto x = atom[i-1];
        atom[i] = i%2 ? x-x/(i+1) : x;
    }
}

Weight central(int v,int a,int t) {
    if (v<=terms*t*t || a<=t) return unit;
    int gap = a*a-t*t;
    int count = (v-terms*t*t+gap-1)/gap;
    if (count>terms) return unit;
    return (unit+atom[count]+1)/2;
}

void advance(int v,int a) {
    auto out = table[a][v%history]+height-1;
    for (int t=0;t<height;t++) out[-t]=central(v,a,t);
    auto smaller = table[a-1][v%history]+height-1;
    if (v<a*a) {
        std::copy_n(smaller+1,terms*a,out+1);
        return;
    }
    auto rem = table[a][(v-a*a)%history]+height-1;
    for (int t=1;t<=terms*a;t++) {
        auto split = (rem[t-a]+rem[t+a]+1)/2;
        out[t] = std::min(unit/2,std::max(smaller[t],split));
    }
}

int main() {
    initializeAtoms();
    for (int v=0;v<=terms*height*height;v++) {
        for (int a=1;a<=height;a++) advance(v,a);
        auto f = table[height][v%history]+height-1;
        assert(f[496]+f[529]<=unit);
        std::cout<<v<<" "<<f[496]<<" "<<f[529]<<"\n";
    }
}
