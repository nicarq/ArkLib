#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <thread>
#include <vector>

namespace {
using Count = unsigned long long;
using Wide = __uint128_t;
constexpr Count unit = 1ull << 54;
constexpr int degree = 128;
constexpr int width = 372;
constexpr int limit = 16 * width;
int8_t cells[12][512][degree];
int8_t taps[12][31];

using Form = std::array<int8_t,width>;
using Table = std::vector<Count>;

Table partition(std::vector<const Form*> rows, std::vector<int> unused, int bound) {
    std::vector<int> common;
    std::vector<int> next;
    int chosen=-1;
    int best=-1;
    for (int j: unused) {
        int head=(*rows.front())[j];
        if (std::all_of(rows.begin()+1, rows.end(),[&](const Form* r){return (*r)[j]==head;})) {
            if (head) common.push_back(std::abs(head));
        } else {
            next.push_back(j);
            int count[33]{};
            int score=0;
            for (auto row: rows) {
                int v=(*row)[j];
                int pair=count[v+16]++;
                score += pair*std::abs(v);
            }
            if (score>best) {chosen=j;best=score;}
        }
    }
    int reach=bound+std::accumulate(common.begin(),common.end(),0);
    Table result(2*reach+1);
    if (next.empty()) {
        for (int s=-reach;s<=reach;++s) result[s+reach] = (s<-528 || s>495) ? unit : 0;
    } else {
        std::map<int,std::vector<const Form*>> buckets;
        for (auto row: rows) buckets[(*row)[chosen]].push_back(row);
        for (auto& item:buckets) {
            auto child=partition(std::move(item.second),next,reach);
            for (int s=0; s<=2*reach; ++s) result[s]=std::min(unit,result[s]+child[s]);
        }
    }
    std::sort(common.rbegin(),common.rend());
    for (int c:common) {
        reach-=c;
        for (int i=0; i<=2*reach; ++i) result[i]=(result[i]+result[i+2*c]+1)>>1;
    }
    result.resize(2*bound+1);
    return result;
}

Count site_bound(int site) {
    std::vector<Form> choices(512);
    std::vector<const Form*> rows;
    for (int col=0;col<512;++col) {
        int k=0;
        for (int r=0;r<12;++r) for(int a:taps[r])
            choices[col][k++]=cells[r][col][(site+128-a)%128];
        rows.push_back(&choices[col]);
    }
    std::vector<int> indices(width);
    std::iota(indices.begin(),indices.end(),0);
    return partition(std::move(rows),std::move(indices),0).at(0);
}

struct Histogram {
    int radius = 0;
    std::array<Count, limit+1> p;

    void make(std::vector<int>& coeff) {
        radius = 0;
        p[0] = unit;
        std::sort(coeff.begin(),coeff.end());
        for (int c: coeff) {
            if (c == 0) continue;
            std::fill_n(p.data()+radius+1,c,0);
            radius += c;
            for (int j = radius; j >= c; --j)
                p[j] = (p[j]+p[j-c]) >> 1;
            for (int j = 0; j < c; ++j) p[j] >>= 1;
        }
    }

    void integrate() {
        for (int j=1; j<=radius; ++j) p[j] += p[j-1];
    }

    Count at(int v) const {
        return v < -radius ? 0 : p[std::min(radius,(v+radius)/2)];
    }
};

struct Stats {
    Wide lower = 0;
    Wide upper = 0;
    Wide merged = 0;
    Wide conditioned = 0;
    Wide tree = 0;
};

void price(int site, const std::vector<int>& cols, const std::array<bool,12>& same,
           const std::vector<int>& multiplicity, Stats& s) {
    std::vector<int> args;
    auto put = [&](int col,bool shared) {
        args.clear();
        for (int r=0; r<12; ++r)
            if (same[r] == shared)
                for (int k: taps[r]) args.push_back(std::abs(cells[r][col][(site+128-k)%128]));
    };
    Histogram base, rest;
    put(cols[0],true);
    base.make(args);
    Count loss = unit - std::accumulate(base.p.begin(),base.p.begin()+base.radius+1,0ull);
    std::vector<Count> costs(base.radius+1,0);
    for (int col: cols) {
        put(col,false);
        rest.make(args);
        rest.integrate();
        Wide lo = 0, hi = Wide(loss)*unit;
        for (int j=0; j<=base.radius; ++j) {
            if (base.p[j]==0) continue;
            int b = 2*j-base.radius;
            Count pass = rest.at(495-b)-rest.at(-529-b);
            lo += Wide(base.p[j])*(rest.p[rest.radius]-pass);
            hi += Wide(base.p[j])*(unit-pass);
            costs[j] = std::min(unit, costs[j]+unit-pass);
        }
        s.lower += lo*multiplicity[col];
        s.upper += hi*multiplicity[col];
        s.merged += hi;
    }
    s.conditioned += Wide(loss)*unit;
    for (int j=0; j<=base.radius; ++j) s.conditioned += Wide(base.p[j])*costs[j];
}

void show(Wide x,bool up) {
    Wide q = (x+(Wide(1)<<59)-1) >> 59;
    if (!up) q = x >> 59;
    Wide top = q*1000000000u;
    std::printf(" %llu",Count((top+(up ? (Wide(1)<<49)-1 : 0)) >> 49));
}
}

int main() {
    if (std::fread(cells,sizeof cells,1,stdin)!=1 || std::fread(taps,sizeof taps,1,stdin)!=1) return 1;
    for (auto& plane: cells) for (auto& row: plane) for (int x: row)
        if (std::abs(x)>16) return 2;
    for (auto& choice: taps) for (int k: choice) if (k<0) return 3;
    std::vector<int> cols;
    std::vector<int> mult(512);
    auto equal = [](int row,int a,int b) {
        return std::equal(cells[row][a],cells[row][a]+128,cells[row][b]);
    };
    std::array<bool,12> same;
    same.fill(true);
    for (int c=0; c<512; ++c) {
        for (int r=0;r<12;++r) same[r] &= equal(r,c,0);
        auto it = std::find_if(cols.begin(),cols.end(),[&](int a) {
            for (int r=0;r<12;++r) if (!equal(r,a,c)) return false;
            return true;
        });
        if (it==cols.end()) {
            cols.push_back(c);
            mult[c]=1;
        } else {
            ++mult[*it];
        }
    }
    constexpr int jobs=6;
    std::array<std::thread,jobs> team;
    std::array<Stats,jobs> stats;
    for (int i=0;i<jobs;++i) team[i]=std::thread([&,i]{
        for (int site=i;site<128;site+=jobs) {
            price(site,cols,same,mult,stats[i]);
            stats[i].tree += Wide(site_bound(site))*unit;
        }
    });
    for (auto& t: team) t.join();
    Stats total;
    for (auto& s: stats) {
        total.lower += s.lower;
        total.upper += s.upper;
        total.merged += s.merged;
        total.conditioned += s.conditioned;
        total.tree += s.tree;
    }
    std::printf("%zu %d",cols.size(),int(std::count(same.begin(),same.end(),true)));
    show(total.lower,false);
    show(total.upper,true);
    show(total.merged,true);
    show(total.conditioned,true);
    show(total.tree,true);
    std::puts("");
}
