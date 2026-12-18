#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;
using Row = std::vector<Word>;
constexpr Wide q = 4294967197;
static_assert((q-1)*(q-1)+(q-1) < UINT64_MAX);

Word inverse(Word v) {
    Wide a = v, r = 1;
    for (Wide n = q-2; n; n >>= 1, a = a*a%q)
        if (n&1) r = r*a%q;
    assert(r*v%q == 1);
    return r;
}

class Basis {
    std::vector<Row> pivots;
public:
    int dimension = 0;
    explicit Basis(int width) : pivots(width) {}

    void insert(Row v) {
        for (size_t i = 0; i < v.size(); ++i) {
            if (!v[i]) continue;
            auto &u = pivots[i];
            if (u.empty()) {
                Word a = inverse(v[i]);
                for (size_t j = i; j < v.size(); ++j) v[j] = Wide(a)*v[j]%q;
                u = std::move(v);
                ++dimension;
                return;
            }
            Wide a = q-v[i];
            for (size_t j = i; j < v.size(); ++j) v[j] = (a*u[j]+v[j])%q;
        }
    }
};

int main() {
    int count, n, d;
    while (std::cin >> count >> n >> d) {
        assert(count > 0 && n > 0 && d > 0);
        std::vector<Row> forms(count, Row(3*n));
        for (auto &v : forms) for (auto &x : v) {
            std::int64_t a;
            if (!(std::cin >> a)) return 2;
            x = (a%std::int64_t(q)+std::int64_t(q))%q;
        }
        std::map<std::pair<int,int>,int> offset;
        int width = 0;
        for (int i = 0; i <= d; ++i) for (int j = 0; j <= d-i; ++j) {
            offset.emplace(std::make_pair(i,j),width);
            width += n;
        }
        assert(width == n*(d+1)*(d+2)/2);
        Basis basis(width);
        for (int i = 0; i < d; ++i) for (int j = 0; j < d-i; ++j) {
            std::array<int,3> block{offset.at({i,j}),offset.at({i,j+1}),offset.at({i+1,j})};
            for (auto &form : forms) {
                if (basis.dimension == width) break;
                Row row(width);
                for (int k = 0; k < 3; ++k)
                    std::copy_n(form.begin()+k*n,n,row.begin()+block[k]);
                basis.insert(std::move(row));
            }
        }
        std::cout << basis.dimension << " " << width << std::endl;
    }
    return std::cin.eof() ? 0 : 1;
}
