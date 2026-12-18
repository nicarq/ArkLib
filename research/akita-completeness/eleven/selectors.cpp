#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Scalar = std::uint64_t;
constexpr Scalar q = 4294967197;
using Row = std::array<Scalar,11>;
using Edge = std::array<int,2>;

Scalar inverse(Scalar a) {
    Scalar x = 1;
    for (Scalar k = q-2; k; k /= 2, a = a*a%q)
        if (k%2) x = x*a%q;
    return x;
}

struct Basis {
    std::array<Row,11> pivot{};
    int rank = 0;

    void add(Row v) {
        for (int i = 0; i < 11; ++i) {
            if (!v[i]) continue;
            if (!pivot[i][i]) {
                Scalar t = inverse(v[i]);
                for (int j = i; j < 11; ++j) pivot[i][j] = t*v[j]%q;
                assert(pivot[i][i]==1);
                ++rank;
                return;
            }
            for (int j = i+1; j < 11; ++j)
                v[j] = (v[j]+q-v[i]*pivot[i][j]%q)%q;
        }
    }
};

Row special(int mask, int u, int j) {
    Row v{};
    for (int r = 0; r < 11; ++r) {
        int i = (256*(66+r)+j-16768)/11;
        if (16768+11*i+u==256*(66+r)+j) v[r] = (mask>>(i%16))&1;
    }
    return v;
}

struct Restrictions {
    std::vector<Edge> tree;
    std::vector<int> other;

    explicit Restrictions(int a) {
        std::array<std::vector<Edge>,52> graph;
        for (int j = 16; j < 256; ++j) {
            if (14<=j-64*a && j-64*a<53) continue;
            int l = j%30, r = 30+j%22;
            graph[l].push_back({r,j});
            graph[r].push_back({l,j});
        }
        std::array<bool,52> seen{};
        std::array<bool,256> used{};
        for (int root = 0; root < 52; ++root) {
            if (seen[root]) continue;
            std::vector<int> todo{root};
            seen[root] = true;
            while (!todo.empty()) {
                int x = todo.back();
                todo.pop_back();
                for (auto [y,j] : graph[x]) {
                    if (used[j]) continue;
                    used[j] = true;
                    if (seen[y]) {
                        other.push_back(j);
                    } else {
                        tree.push_back({j,y});
                        todo.push_back(y);
                        seen[y] = true;
                    }
                }
            }
        }
        assert(tree.size()==50 && tree.size()+other.size()==(a==0 ? 203 : 201));
    }

    int gain(int mask, int u) const {
        std::array<Row,52> potentials{};
        for (auto [j,y] : tree) {
            int x = j%30+30+j%22-y;
            auto v = special(mask,u,j);
            for (int i = 0; i < 11; ++i) potentials[y][i] = (v[i]+q-potentials[x][i])%q;
        }
        Basis b;
        for (int j : other) {
            auto v = special(mask,u,j);
            for (int i = 0; i < 11; ++i)
                v[i] = (v[i]+2*q-potentials[j%30][i]-potentials[30+j%22][i])%q;
            b.add(v);
            if (b.rank==11) break;
        }
        return b.rank;
    }
};

int main() {
    for (int a = 0; a < 4; ++a) {
        Restrictions window(a);
        std::array<int,12> counts{};
        std::array<int,12> first{};
        for (int mask = 0; mask < 65536; ++mask) {
            if ((mask&255)==(mask>>8)) continue;
            int d = 0;
            for (int u = 0; u < 11 && d<11; ++u) d = std::max(d,window.gain(mask,u));
            assert(d>=9);
            if (counts[d]++==0) first[d] = mask;
        }
        assert(counts[9]+counts[10]+counts[11]==65280);
        for (int d = 9; d<=11; ++d)
            if (counts[d]) std::cout<<a<<" "<<d<<" "<<counts[d]<<" "<<first[d]<<"\n";
    }
}
