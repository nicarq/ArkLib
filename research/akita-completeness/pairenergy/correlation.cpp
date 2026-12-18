#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>

using Cell = std::array<std::int8_t,128>;
using Lags = std::array<std::int64_t,128>;
static std::array<Cell,30720> source;

std::int64_t normSquared(const Lags& values) {
    std::int64_t s = 0;
    for (auto x : values) s += x*x;
    return s;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    std::ifstream input(argv[1],std::ios::binary);
    input.read(reinterpret_cast<char*>(&source),sizeof(source));
    assert(input && input.peek()==EOF);
    for (int r=0; r<512; ++r) {
        Lags front{}, images{}, tail{}, total{};
        for (int i=r; i<30720; i+=512) {
            auto& target = i<15808 ? front : i<29696 ? images : tail;
            auto& x = source[i];
            for (int d=0; d<128; ++d) {
                int sum = 0;
                for (int j=0; j<128-d; ++j) sum += x[j]*x[j+d];
                for (int j=128-d; j<128; ++j) sum -= x[j]*x[j+d-128];
                target[d] += sum;
                total[d] += sum;
            }
        }
        std::cout << r;
        for (auto& part : {front,images,tail,total}) {
            assert(part[64]==0);
            for (int i=1; i<64; ++i) assert(part[128-i]==-part[i]);
            std::cout << " " << part[0] << " " << normSquared(part);
        }
        std::cout << "\n";
    }
}
