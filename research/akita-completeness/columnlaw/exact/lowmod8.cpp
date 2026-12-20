// Subset sums for the low-digit fourth moment with residues modulo 8 (mod8.md).
//
//   lowmod8 SOURCE r...                 one line per pair r: "r a R(key) for the 69 keys"
//   lowmod8 SOURCE --unit r...          the same sums with every attenuation replaced by 1
//   lowmod8 SOURCE --cell l r...        the sums over the 128 rows of cell r + 512 l only
//   lowmod8 SOURCE --cell-unit l r...   --cell with every attenuation replaced by 1
//   lowmod8 SOURCE --subset r W M i...  site counts per label tuple and per-key sums of one subset
//   lowmod8 --constants                 the factors J_a(c) for a = 1..30
//
// SOURCE is NAME.source (int8, 30 x 1024 x 128); pair r uses cells r and r + 512. A key
// (n1, n3, n2, n4) with d = n1 + n3 + n2 + n4 in 1..4 counts rows labelled +-1, +-3, +-2 and 4
// modulo 8; `keys` fixes the order. Every sum is scaled by 10^12 and rounded up:
//
//   R(key) = sum over ordered tuples of d distinct rows, labelled in that order, of
//            prod w_i * 2^-(n1+n3+n2) * sum over the signs of the labels of
//            (support average of prod_s |cos(pi v_s / 8)|, bounded as in mod8.md section 2).
//
// Each translation orbit of row subsets is visited through the representatives of
// powers/parity.cpp. For a representative with Wt = sum and M = max of prod w over its 128
// translations, and a label tuple with h_c sites of loss lambda_c (.076, .617, .292, 1 for the
// classes +-1, +-3, +-2, 4) and Lambda = 76 h1 + 617 h3 + 292 h2 + 1000 h4 (thousandths), the
// orbit is charged
//   min( Wt exp(-(0.245 Lambda - 765 a)_+ / 1000),
//        exp(-0.245 Lambda / 1000) (Wt + M sum_c h_c (e^{0.765 a lambda_c} - 1) / a) )
// with a the number of blocks holding a coefficient not divisible by 8 in either cell.
// Label tuples are visited once per orbit of the units {1, 3, 5, 7} of Z/8.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <initializer_list>
#include <string>
#include <vector>

#if defined(__ARM_NEON)
#include <arm_neon.h>
using V = uint8x16_t;
static inline V vxor(V a, V b) { return veorq_u8(a, b); }
static inline V vand(V a, V b) { return vandq_u8(a, b); }
static inline V vor(V a, V b) { return vorrq_u8(a, b); }
static inline V vandnot(V a, V b) { return vbicq_u8(a, b); }
static inline V vselect(V m, V a, V b) { return vbslq_u8(m, a, b); }
static inline V vzero() { return vdupq_n_u8(0); }
static inline V vload(const uint8_t* p) { return vld1q_u8(p); }
struct Count {
    uint8x16_t c = vdupq_n_u8(0);
    void add(V x) { c = vaddq_u8(c, vcntq_u8(x)); }
    int sum() const { return vaddlvq_u8(c); }
};
#else
struct V { uint64_t a, b; };
static inline V vxor(V x, V y) { return {x.a^y.a, x.b^y.b}; }
static inline V vand(V x, V y) { return {x.a&y.a, x.b&y.b}; }
static inline V vor(V x, V y) { return {x.a|y.a, x.b|y.b}; }
static inline V vandnot(V x, V y) { return {x.a&~y.a, x.b&~y.b}; }
static inline V vselect(V m, V x, V y) { return {(m.a&x.a)|(~m.a&y.a), (m.b&x.b)|(~m.b&y.b)}; }
static inline V vzero() { return {0, 0}; }
static inline V vload(const uint8_t* p) { V v; memcpy(&v, p, 16); return v; }
struct Count {
    int c = 0;
    void add(V x) { c += __builtin_popcountll(x.a)+__builtin_popcountll(x.b); }
    int sum() const { return c; }
};
#endif

using Word = uint64_t;
using Wide = __uint128_t;
constexpr int MAXB = 30, TOP = 70000, STATES = 106;
constexpr Word SCALE = 1000000000000ULL;

static int8_t source[30][1024][128];
static Word upper[TOP+1], weight4[8][8][8][8], wmax4[8][8][8][8], jensen[4];
static int active, live[MAXB];
static std::vector<V> rowv;                       // [row][label 1..7][plane][block]
static bool unit_mode;
static int one_cell = -1;
static FILE* trace;
static Wide acc[625];                             // index n1 + 5 n3 + 25 n2 + 125 n4

enum Kind : uint8_t { ODD, ALL4, NORM, UNNORM };
static const int CLS[8] = {-1, 0, 2, 1, 3, 1, 2, 0};    // label -> 0: +-1, 1: +-3, 2: +-2, 3: 4
static const int STEP[4] = {1, 5, 25, 125}, STEP3[4] = {5, 1, 25, 125};

struct Meta { uint8_t kind; int16_t key, key3; uint8_t label[4]; };
static V planes[3][STATES][3*MAXB];
static Meta meta[3][STATES];
static int filled[3];

static int wt(int index) { return index%8 < 2 ? 1 : 2; }

static void tables() {
    Word v = SCALE*1000;
    for (auto& x : upper) {
        x = (v+999)/1000;
        v = (v*1000+1000)/1001;
    }
    for (int i = 0; i < 8; i++) for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++) for (int c = 0; c < 8; c++)
            for (int j = 0; j < 8; j += 2) {
                Word w = 1;
                for (int s : {i, a, b, c}) w *= wt(s+j);
                weight4[i][a][b][c] += 32*w;
                wmax4[i][a][b][c] = std::max(wmax4[i][a][b][c], w);
            }
}

static Word mass(std::initializer_list<int> rows) {
    Word sum = 0;
    for (int h = 0; h < 8; h += 2) {
        Word p = 32;
        for (int x : rows) p *= wt(x+h);
        sum += p;
    }
    return sum;
}

static Word heaviest(std::initializer_list<int> rows) {
    Word best = 0;
    for (int h = 0; h < 8; h += 2) {
        Word p = 1;
        for (int x : rows) p *= wt(x+h);
        best = std::max(best, p);
    }
    return best;
}

static const int LOSS[4] = {76, 617, 292, 1000};          // thousandths, classes +-1, +-3, +-2, 4

// at least 2^32 (e^{0.765 a loss / 1000} - 1) / a
static Word jensen_factor(int a, int loss) {
    long double k = (expl(0.765L*a*loss/1000.0L)-1)/a*4294967296.0L;
    return Word(ceill(k*(1+1e-9L)))+1;
}

static void prepare(int r) {
    active = 0;
    for (int b = 0; b < 30; b++) {
        bool any = false;
        for (int l = 0; l < 2; l++) for (int j = 0; j < 128; j++) any |= (source[b][r+l*512][j] & 7) != 0;
        if (any) live[active++] = b;
    }
    for (int c = 0; c < 4; c++) jensen[c] = jensen_factor(std::max(active, 1), LOSS[c]);
    rowv.assign(size_t(256)*7*3*active, vzero());
    for (int l = 0; l < 2; l++) for (int t = 0; t < 128; t++) {
        int row = 2*t+l;
        for (int k = 0; k < active; k++) {
            const int8_t* cell = source[live[k]][r+l*512];
            for (int L = 1; L <= 7; L++) {
                uint8_t bits[3][16] = {};
                for (int s = 0; s < 128; s++) {
                    int v = cell[(t-s+128)%128];
                    if (t < s) v = -v;
                    int m = ((L*v)%8+8)%8;
                    for (int p = 0; p < 3; p++) bits[p][s/8] |= ((m >> p) & 1) << (s%8);
                }
                for (int p = 0; p < 3; p++)
                    rowv[((size_t(row)*7+L-1)*3+p)*active+k] = vload(bits[p]);
            }
        }
    }
}

static inline Wide bound(int h1, int h3, int h2, int h4, Word wtot, Word wmax) {
    if (unit_mode) return Wide(wtot)*SCALE;
    long lam = 76L*h1+617L*h3+292L*h2+1000L*h4;
    long e0 = 245*lam/1000;
    long ea = std::max(0L, e0-765L*active);
    Wide plain = Wide(wtot)*upper[std::min(ea, long(TOP))];
    Word u0 = upper[std::min(e0, long(TOP))];
    Wide spread = Wide(jensen[0])*h1+Wide(jensen[1])*h3+Wide(jensen[2])*h2+Wide(jensen[3])*h4;
    Wide averaged = Wide(wtot)*u0+((Wide(wmax)*spread*u0+0xffffffffu) >> 32);
    return plain < averaged ? plain : averaged;
}

static inline int child_kind(int kind, int L) {
    if (kind == ODD) return ODD;
    if (L & 1) return L == 1 ? ODD : -1;
    if (L == 4) return kind;
    if (kind == ALL4) return L == 2 ? NORM : UNNORM;
    return kind;
}

// Extend every state of depth `depth`-1 (the empty root when depth = 0) by `row` with each
// allowed label; store the children unless LAST, and charge the canonical ones.
template <int NB, bool LAST>
static void extend(int depth, int row, Word wtot, Word wmax) {
    static const V zero[3*MAXB] = {};
    static const Meta root = {ALL4, 0, 0, {0, 0, 0, 0}};
    int parents = depth ? filled[depth-1] : 1, count = 0;
    for (int p = 0; p < parents; p++) {
        const V* par = depth ? planes[depth-1][p] : zero;
        const Meta& pm = depth ? meta[depth-1][p] : root;
        for (int L = 1; L <= 7; L++) {
            int kind = child_kind(pm.kind, L);
            if (kind < 0 || (LAST && kind == UNNORM)) continue;
            const V* q = &rowv[(size_t(row)*7+L-1)*3*NB];
            V* out = LAST ? nullptr : planes[depth][count];
            Count co, c3, c2, c4;
            for (int k = 0; k < NB; k++) {
                V p0 = par[k], p1 = par[NB+k], p2 = par[2*NB+k];
                V q0 = q[k], q1 = q[NB+k], q2 = q[2*NB+k];
                V s0 = vxor(p0, q0), c0 = vand(p0, q0);
                V x1 = vxor(p1, q1), s1 = vxor(x1, c0);
                V s2 = vxor(vxor(p2, q2), vselect(x1, c0, p1));
                if (!LAST) { out[k] = s0; out[NB+k] = s1; out[2*NB+k] = s2; }
                co.add(s0);
                c3.add(vand(s0, vxor(s1, s2)));
                c2.add(vandnot(s1, s0));
                c4.add(vandnot(s2, vor(s0, s1)));
            }
            int c = CLS[L];
            int key = pm.key+STEP[c], key3 = pm.key3+STEP3[c];
            if (!LAST) {
                Meta& m = meta[depth][count++];
                m = pm;
                m.kind = kind;
                m.key = key;
                m.key3 = key3;
                m.label[depth] = L;
            }
            if (kind == UNNORM) continue;
            int ho = co.sum(), h3 = c3.sum(), h2 = c2.sum(), h4 = c4.sum(), h1 = ho-h3;
            if (trace) {
                for (int j = 0; j < depth; j++) fprintf(trace, "%d ", pm.label[j]);
                fprintf(trace, "%d : %d %d %d %d\n", L, h1, h3, h2, h4);
            }
            if (kind == ODD) {
                acc[key] += 2*bound(h1, h3, h2, h4, wtot, wmax);
                acc[key3] += 2*bound(h3, h1, h2, h4, wtot, wmax);
            } else {
                acc[key] += (kind == ALL4 ? 1 : 2)*bound(h1, h3, h2, h4, wtot, wmax);
            }
        }
    }
    if (!LAST) filled[depth] = count;
}

template <int NB>
static void enumerate() {
    // Rows of one cell have indices of one parity and translations keep the parity, so the
    // representatives of the subsets of cell l are those with first row l and even gaps.
    const int step = one_cell < 0 ? 1 : 2;
    for (int i = 0; i < 2; i++) {
        if (one_cell >= 0 && i != one_cell) continue;
        extend<NB, false>(0, i, 224, 2);
        for (int a = step; a <= 128; a += step) {
            int j1 = i+a;
            // translating {i, i + 128} by 64 gives the same pair, so its orbit is counted twice
            Word pair = mass({i, j1})/(a == 128 ? 2 : 1);
            extend<NB, false>(1, j1%256, pair, heaviest({i, j1}));
            for (int b = 2*a; b <= 256-a; b += step) {
                int j = (i+b)%256;
                extend<NB, false>(2, j, mass({i, j1, j}), heaviest({i, j1, j}));
                const Word* w = weight4[i][j1%8][j%8];
                const Word* m = wmax4[i][j1%8][j%8];
                for (int c = b+a; c <= 256-a; c += step) {
                    int q = (i+c)%256;
                    extend<NB, true>(3, q, w[q%8], m[q%8]);
                }
            }
        }
    }
}

template <int NB>
static void subset(const std::vector<int>& rows, Word wtot, Word wmax) {
    int d = rows.size();
    for (int depth = 0; depth+1 < d; depth++) extend<NB, false>(depth, rows[depth], wtot, wmax);
    std::fill(std::begin(acc), std::end(acc), 0);
    trace = stdout;
    extend<NB, true>(d-1, rows[d-1], wtot, wmax);
    trace = nullptr;
}

using Runner = void (*)();
using SubsetRunner = void (*)(const std::vector<int>&, Word, Word);
template <int... N> struct Table {
    static constexpr Runner run[] = {nullptr, enumerate<N>...};
    static constexpr SubsetRunner sub[] = {nullptr, subset<N>...};
};
using Dispatch = Table<1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                       21, 22, 23, 24, 25, 26, 27, 28, 29, 30>;

struct Key { int n1, n3, n2, n4; };
static std::vector<Key> keys() {
    std::vector<Key> out;
    for (int d = 1; d <= 4; d++)
        for (int n1 = d; n1 >= 0; n1--)
            for (int n3 = d-n1; n3 >= 0; n3--)
                for (int n2 = d-n1-n3; n2 >= 0; n2--) out.push_back({n1, n3, n2, d-n1-n3-n2});
    return out;
}

static std::string decimal(Wide v) {
    std::string s;
    do { s += char('0'+int(v%10)); v /= 10; } while (v);
    return std::string(s.rbegin(), s.rend());
}

static void print_sums(int only) {
    static const Wide fact[5] = {1, 1, 2, 6, 24};
    for (const Key& k : keys()) {
        if (only && k.n1+k.n3+k.n2+k.n4 != only) continue;
        Wide f = fact[k.n1]*fact[k.n3]*fact[k.n2]*fact[k.n4];
        Wide den = Wide(1) << (k.n1+k.n3+k.n2);
        Wide v = acc[k.n1+5*k.n3+25*k.n2+125*k.n4]*f;
        printf(" %s", decimal((v+den-1)/den).c_str());
    }
    printf("\n");
}

static void measure(int r) {
    prepare(r);
    assert(active >= 1);
    std::fill(std::begin(acc), std::end(acc), 0);
    Dispatch::run[active]();
    printf("%d %d", r, active);
    print_sums(0);
    fflush(stdout);
}

static void load(const char* path) {
    std::ifstream in(path, std::ios::binary);
    in.read(reinterpret_cast<char*>(source), sizeof source);
    assert(in && in.get() == EOF);
}

int main(int argc, char** argv) {
    tables();
    if (argc == 2 && std::string(argv[1]) == "--constants") {
        for (int a = 1; a <= 30; a++) {
            printf("%d", a);
            for (int c = 0; c < 4; c++) printf(" %llu", (unsigned long long)jensen_factor(a, LOSS[c]));
            printf("\n");
        }
        return 0;
    }
    assert(argc >= 3);
    load(argv[1]);
    std::string mode = argv[2];
    if (mode == "--subset") {
        assert(argc >= 7);
        int r = atoi(argv[3]);
        Word wtot = strtoull(argv[4], nullptr, 10), wmax = strtoull(argv[5], nullptr, 10);
        std::vector<int> rows;
        for (int i = 6; i < argc; i++) rows.push_back(atoi(argv[i]));
        assert(rows.size() <= 4);
        prepare(r);
        assert(active >= 1);
        printf("active %d J %llu %llu %llu %llu\n", active, (unsigned long long)jensen[0],
               (unsigned long long)jensen[1], (unsigned long long)jensen[2], (unsigned long long)jensen[3]);
        Dispatch::sub[active](rows, wtot, wmax);
        printf("sums");
        print_sums(rows.size());
        return 0;
    }
    int first = 2;
    if (mode == "--unit") {
        unit_mode = true;
        first = 3;
    }
    if (mode == "--cell" || mode == "--cell-unit") {
        unit_mode = mode == "--cell-unit";
        one_cell = atoi(argv[3]);
        assert(one_cell == 0 || one_cell == 1);
        first = 4;
    }
    for (int i = first; i < argc; i++) measure(atoi(argv[i]));
}
