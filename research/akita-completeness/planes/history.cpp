#include "model/moving/history.hpp"
#include "paired.hpp"

int main(int argc, char** argv) {
    assert(argc == 2);
    bool highRank = string(argv[1]) == "five";
    P tape = loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size() == 1024);
    int depth = highRank ? 3 : 6;
    assert(int(p.S[0].size()) == depth);
    for (int i=0; i<depth; i++) assert(p.S[0][i].first == 228+i);
    for (int r=1; r<5; r++) assert(p.S[r].empty());
    P earlier(1024*2048);
    for (auto [b,k,s] : p.input.entries)
        for (int j=0; j<2048; j++) earlier[b*2048+j] += s*tape[k*2048+j];
    for (Z& x : earlier) x = center(x);
    assert(earlier == p.earlier);
    for (int i=0; i<1024; i++) {
        const auto& [offset,words] = p.outer[i/128].at(i%128);
        assert(offset == 88*(i%128));
        for (int j=0; j<2048; j++) {
            Z x = 0;
            for (int d=10; d>=0; d--) x = 8*x+words[(11*(j/256)+d)*256+j%256];
            assert(x == earlier[i*2048+j]);
        }
    }
    P z(2048);
    for (auto [b,k,s] : p.input.entries) if (k == 38) {
        auto c = p.mask(0,b);
        for (int j=0; j<2048; j++) z[j] += s*c[j];
    }
    P value(4096);
    for (auto& [h,x] : p.S[0]) accumulateProduct(value,x,slice(tape,h,2048));
    assert(reduced(value) == slice(p.T,0,2048));
    for (int j=0; j<2048; j++) {
        Z v = 0;
        for (int i=depth-1; i>=0; i--) v = v*8+p.S[0][i].second[j];
        assert(v == z[j] && -149796 <= v && v <= 112347);
    }
    cout << depth << " nonzero response planes, lane zero " << z[0] << endl;
    P logical(8*2048);
    digits(logical,0,reduced(value),16,8,256);
    P src = slice(p.S2,15,1024*128);
    assert(pack(logical) == P(src.begin()+28*2048,src.begin()+36*2048));
    auto images = linear(p.setup,src,1024,10);
    assert(images.size() == 1280 && !zero(images));
    assert(mod(Wide(ii)*ii) == q-1);
    if (string(argv[1]) == "six") {
        pairedHistory(p,tape,src,images);
        return 0;
    }
    int kept = 0;
    for (int a=0; a<10; a++) {
        int left = 28+64*a;
        int u = highRank ? 2 : 2+(a+1)%4;
        int v = highRank ? 1-a%2 : 2+(a+2)%4;
        vector<int> delta(1024);
        for (auto [b,k,s] : p.input.entries) delta[b] += s*((k==228+u)-(k==228+v));
        int changed = 0;
        for (int i=0; i<1024; i++) {
            for (int j=0; j<88; j++) {
                int address = (88*(i%128)+j)/8;
                if (left <= address && address < left+8) {
                    assert(delta[i] == 0);
                    kept++;
                }
            }
            changed += delta[i] != 0;
        }
        assert(changed > 0);
        P moved(4096);
        for (auto& [h,x] : p.S[0]) {
            P term = slice(tape,h,2048);
            term[0] = center(term[0]+(h==228+u)-(h==228+v));
            accumulateProduct(moved,x,term);
        }
        auto y = reduced(moved);
        for (Z sign : {ii,-ii}) {
            bool different = false;
            for (int j=0; j<1024; j++) {
                different |= mod(y[j]-p.T[j]+Wide(sign)*(y[j+1024]-p.T[j+1024])) != 0;
            }
            assert(different);
        }
    }
    assert(kept == 10*8*64);
    cout << "all 5120 projected B0 pieces fixed under the ten respective variations" << endl;
    cout << "each variation changes both T1 components and some unprojected T0 observations" << endl;
}
