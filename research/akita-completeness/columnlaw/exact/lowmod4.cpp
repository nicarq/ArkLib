// Subset sums for the low-digit fourth moment with residues modulo 4 (exact.md, section 3).
//
//   lowmod4 NAME [first last]   reads NAME.source, prints one line per pair r:
//   r active  R(1,0) R(0,1) R(2,0) R(1,1) R(0,2) R(3,0) ... R(0,4)     (scaled by 10^12, rounded up)
//
// R(no,n2) = sum over ordered tuples of no+n2 distinct rows, the first no labelled "odd" and the
// rest labelled "2", of prod w_i * 2^-no * sum_{alpha in {1,3}^no} B, with
//   v_s = sum_odd alpha_i a_is + 2 sum_two a_is  (mod 4),
//   h1 = #{s : v_s odd},  h2 = #{s : v_s = 2 mod 4},
//   B = exp(-(245 (76 h1 + 292 h2) - 292*765*active)_+ / 10^6)   (rounded up by the table),
// and active the number of blocks with a coefficient not divisible by 4 in either cell.
// Subsets are enumerated by the representatives of powers/parity.cpp; the sum over alpha is
// invariant under the common translations, which only negate whole rows or whole sites.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Word = uint64_t;
using Wide = __uint128_t;
constexpr int MAXW = 60;
constexpr Word SCALE = 1000000000000ULL;
static int8_t source[30][1024][128];
static Word P0[256][MAXW], P1[256][MAXW];
static Word upper[70001], weight4[8][8][8][8];
static int words, active;
static Wide acc[5][5];

static void tables() {
    Word v = SCALE*1000;
    for (auto& x : upper) {
        x = (v+999)/1000;
        v = (v*1000+1000)/1001;
    }
    for (int i = 0; i < 8; i++) for (int a = 0; a < 8; a++)
        for (int b = 0; b < 8; b++) for (int c = 0; c < 8; c++)
            for (int j = 0; j < 8; j += 2) {
                int w = 32;
                for (int s : {i, a, b, c}) w *= ((s+j)%8 < 2 ? 1 : 2);
                weight4[i][a][b][c] += w;
            }
}

static int mass(int i, int j = -1, int k = -1) {
    int sum = 0;
    for (int h = 0; h < 8; h += 2) {
        int a = (i+h)%8 < 2 ? 1 : 2;
        int b = j < 0 || (j+h)%8 < 2 ? 1 : 2;
        int c = k < 0 || (k+h)%8 < 2 ? 1 : 2;
        sum += 32*a*b*c;
    }
    return sum;
}

static void prepare(int r) {
    vector<int> live;
    for (int b = 0; b < 30; b++) {
        bool any = false;
        for (int l = 0; l < 2; l++) for (int j = 0; j < 128; j++) any |= (source[b][r+l*512][j] & 3) != 0;
        if (any) live.push_back(b);
    }
    active = live.size();
    words = 2*active;
    for (int l = 0; l < 2; l++) for (int t = 0; t < 128; t++) {
        int row = 2*t+l;
        for (int k = 0; k < active; k++) {
            const auto& cell = source[live[k]][r+l*512];
            for (int half = 0; half < 2; half++) {
                Word x0 = 0, x1 = 0;
                for (int bit = 0; bit < 64; bit++) {
                    int s = 64*half+bit;
                    int v = cell[(t-s+128)%128];
                    if (t < s) v = -v;
                    v &= 3;
                    x0 |= Word(v & 1) << bit;
                    x1 |= Word(v >> 1) << bit;
                }
                P0[row][2*k+half] = x0;
                P1[row][2*k+half] = x1;
            }
        }
    }
}

struct State { Word s0[MAXW], s1[MAXW]; int no, n2; };
static State stack_[4][41];
static int filled[4];

static inline Word bound(int h1, int h2) {
    long e = 245L*(76L*h1+292L*h2)-292L*765L*active;
    if (e < 0) e = 0;
    e /= 1000;
    return upper[e > 70000 ? 70000 : e];
}

// Extend every state of depth d-1 by `row` with the three choices; store at depth d unless last.
static void extend(int depth, int row, Word w, bool last) {
    const Word* b0 = P0[row];
    const Word* b1 = P1[row];
    int count = 0;
    int parents = depth ? filled[depth-1] : 1;
    for (int p = 0; p < parents; p++) {
        const State* par = depth ? &stack_[depth-1][p] : nullptr;
        int pno = par ? par->no : 0, pn2 = par ? par->n2 : 0;
        for (int choice = 0; choice < 3; choice++) {
            if (choice == 1 && pno == 0) continue;      // the first odd row has alpha = 1
            int no = pno+(choice < 2), n2 = pn2+(choice == 2);
            State* out = last ? nullptr : &stack_[depth][count];
            int h1 = 0, h2 = 0;
            for (int t = 0; t < words; t++) {
                Word t0 = choice == 2 ? 0 : b0[t];
                Word t1 = choice == 0 ? b1[t] : choice == 1 ? (b1[t]^b0[t]) : b0[t];
                Word p0 = par ? par->s0[t] : 0, p1 = par ? par->s1[t] : 0;
                Word n0 = p0^t0, n1 = p1^t1^(p0&t0);
                h1 += __builtin_popcountll(n0);
                h2 += __builtin_popcountll(n1&~n0);
                if (out) { out->s0[t] = n0; out->s1[t] = n1; }
            }
            if (out) { out->no = no; out->n2 = n2; }
            count++;
            // 2^-no sum over alpha = 2^(1-no) sum over alpha with the first sign fixed; unit 1/8
            Word factor = no ? (16 >> no) : 8;
            acc[no][n2] += Wide(w)*factor*bound(h1, h2);
        }
    }
    if (!last) filled[depth] = count;
}

static void measure(int r) {
    prepare(r);
    for (auto& a : acc) for (auto& x : a) x = 0;
    for (int i = 0; i < 2; i++) {
        extend(0, i, 224, false);
        for (int a = 1; a <= 128; a++) {
            int j1 = i+a;
            extend(1, j1%256, mass(i, j1), false);
            for (int b = 2*a; b <= 256-a; b++) {
                int j = (i+b)%256;
                extend(2, j, mass(i, j1, j), false);
                const Word* w = weight4[i][j1%8][j%8];
                for (int c = b+a; c <= 256-a; c++) {
                    int q = (i+c)%256;
                    extend(3, q, w[q%8], true);
                }
            }
        }
    }
    cout << r << " " << active;
    Wide fact[5] = {1, 1, 2, 6, 24};
    for (int d = 1; d <= 4; d++)
        for (int no = d; no >= 0; no--) {
            int n2 = d-no;
            Wide v = acc[no][n2]*fact[no]*fact[n2];
            cout << " " << (unsigned long long)((v+7)/8/1) ;
        }
    cout << "\n" << flush;
}

int main(int argc, char** argv) {
    assert(argc == 2 || argc == 4);
    ifstream in(string(argv[1])+".source", ios::binary);
    in.read(reinterpret_cast<char*>(source), sizeof source);
    assert(in && in.get() == EOF);
    tables();
    int first = argc == 4 ? atoi(argv[2]) : 0, last = argc == 4 ? atoi(argv[3]) : 512;
    for (int r = first; r < last; r++) measure(r);
}
