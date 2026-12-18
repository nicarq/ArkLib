#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>

using Cost = std::int64_t;
using Cell = std::array<std::int8_t,128>;
using Strip = std::array<Cost,128>;
using Source = std::array<std::array<Cell,1024>,30>;

static Source source;

Cost retained(const Strip& costs, int gap) {
    Cost full = 0, lost = 0;
    for (int i=0; i<128; ++i) {
        full += costs[i];
        if (i<gap) lost += costs[i];
    }
    Cost largest = lost;
    for (int i=0; i<127; ++i) {
        lost += costs[(i+gap)%128] - costs[i];
        largest = std::max(largest,lost);
    }
    return full-largest;
}

Cost matching(int x, int y) {
    Cost square = (x+y)*(x+y);
    return 301000*(square+4*x*y)-120*square*square;
}

int coefficient(const Cell& cell, int offset) {
    return offset<0 ? -cell[128+offset] : cell[offset];
}

void pairCosts(int r) {
    Cost trace=0, least=INT64_MAX;
    for (int a : {r,r+512}) for (int b : {r,r+512}) for (int d=0;d<128;++d) {
        Cost dot=0;
        Strip plus{},minus{};
        for (const auto& block : source) {
            for (int t=0; t<128; ++t) {
                int x=coefficient(block[a],-t);
                int y=coefficient(block[b],d-t);
                dot+=x*y;
                plus[t]+=matching(x,y);
                minus[t]+=matching(x,-y);
            }
        }
        trace+=(d%4==0 ? 416 : 384)*dot*dot;
        auto price=[](const Strip& f){return 190*retained(f,2)+55*retained(f,7);};
        least=std::min(least,price(plus));
        if (a!=b || d!=0) least=std::min(least,price(minus));
    }
    std::cout<<r<<" "<<trace<<" "<<least<<"\n";
}

int main(int argc,char**argv) {
    assert(argc==2);
    static_assert(sizeof(source)==30*1024*128);
    std::ifstream input(argv[1],std::ios::binary);
    input.read(reinterpret_cast<char*>(&source),sizeof(source));
    assert(input && input.peek()==EOF);
    for (const auto& row:source) for (const auto& cell:row)
        for (int z:cell) assert(-16<=z && z<=16);
    for (int r=0;r<512;++r) pairCosts(r);
}
