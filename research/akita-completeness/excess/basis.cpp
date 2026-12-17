#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Z = std::uint64_t;
using Row = std::array<Z,128>;
constexpr Z q = 4294967197;

Z inverse(Z v) {
    Z r = 1;
    for (Z i=q-2;i;i>>=1) {
        if (i&1) r = r*v%q;
        v = v*v%q;
    }
    return r;
}

struct Echelon {
    std::array<Row,128> rows{};
    std::vector<int> witnesses;
    std::string mask = std::string(128,'C');

    void insert(Row v,int label) {
        for (int site=0;site<128;site++) if (v[site]&&mask[site]=='C') mask[site]='R';
        for (int step=0;step<128;step++) {
            int i = step<96 ? 4*(step/3)+step%3+1 : (step-96)*4;
            if (!v[i]) continue;
            auto &row = rows[i];
            if (!row[i]) {
                auto d = inverse(v[i]);
                for (int j=0;j<128;j++) row[j] = d*v[j]%q;
                assert(row[i]==1);
                witnesses.push_back(label);
                mask[i] = 'P';
                return;
            }
            auto factor = q-v[i];
            for (int j=0;j<128;j++) v[j] = (v[j]+factor*row[j])%q;
        }
    }
};

void certify(std::ifstream& source) {
    std::array<std::int8_t,1024*128> data{};
    source.read(reinterpret_cast<char*>(data.data()),data.size());
    assert(source.good());
    Echelon basis;
    for (int h=1;h<1024&&basis.witnesses.size()<128;h++) {
        auto difference = [&](int j) {
            int k = (j+128)%128;
            int x = data[128*h+k]-data[k];
            return j<0||j>=128 ? -x : x;
        };
        for (int k=0;k<4;k++) {
            Row v;
            for (int j=0;j<128;j++) {
                int x = k ? difference(j-16*k)+difference(j+16*k) : difference(j);
                v[j] = (std::int64_t(q)+x)%q;
            }
            basis.insert(v,4*h+k);
        }
    }
    assert(basis.witnesses.size()%4==0);
    std::cout<<basis.mask;
    for (auto v:basis.witnesses) std::cout<<" "<<v;
    std::cout<<"\n";
}
}

int main(int argc,char** argv) {
    assert(argc==2);
    std::ifstream source(argv[1],std::ios::binary);
    for (int b=0;b<30;b++) certify(source);
    assert(source.peek()==EOF);
}
