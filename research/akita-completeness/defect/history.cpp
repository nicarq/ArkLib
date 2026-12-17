#include "model/moving/history.hpp"

P block(const History& p, int b, int piece) {
    auto& [start, digits0] = p.outer[b].at(piece/88);
    assert(start == (piece/88)*88);
    return slice(digits0, piece-start, 256);
}

P aggregate(const P& data, int chunk, int origin) {
    P out(256);
    for (int i=10; i>=0; --i) {
        int piece = 11*chunk+i-origin;
        if (piece >= 0 && 256*(piece+1) <= int(data.size())) {
            for (int j=0; j<256; ++j)
                out[j] = center(8*out[j]+data[piece*256+j]);
        } else {
            for (Z& x : out) x = center(8*x);
        }
    }
    return out;
}

void mixed(const History& p) {
    P opening(11*p.e0.size());
    digits(opening,0,p.e0,8,11,256);
    P source = slice(p.S2,15,1024*128);
    P logical(8*2048);
    digits(logical,0,slice(p.T,0,2048),16,8,256);
    assert(p.S[1].empty() && p.f0.size() == 65536);
    int differences=0, groups=0, bitsRead=0;
    for (int a=0; a<10; ++a) {
        int start = 512*a+224;
        int last = a ? (start+64)/11-1 : 26;
        for (int i=(start+10)/11; i<=last; ++i) {
            P residue(256), factor(256);
            for (int d=10; d>=0; --d) {
                int k=11*i+d;
                P terms = block(p,7,k);
                for (int b=0; b<7; ++b) {
                    auto other = block(p,b,k);
                    for (int j=0; j<256; ++j) terms[j] -= other[j];
                }
                differences += !zero(terms);
                for (int j=0; j<256; ++j) residue[j] = center(8*residue[j]+terms[j]);
                if (k<256) bitsRead += 256;
                P piece = slice(source,k-512*a,256);
                for (int j=0; j<256; ++j) factor[j] = center(8*factor[j]+piece[j]);
            }
            assert(zero(residue));
            assert(aggregate(opening,i,0) == slice(p.e0,i,256));
            auto combinedLogical = aggregate(logical,i,start);
            auto code = pack(combinedLogical);
            for (auto& x : code) x = center(x);
            assert(code == factor);
            if (i==26) {
                for (int j=0; j<256; j++)
                    assert(combinedLogical[j] == logical[62*256+j]+8*logical[63*256+j]);
            }
            auto combined = aggregate(p.f0,i,0);
            if (11*i>=256) assert(zero(combined));
            else assert(!zero(combined));
            groups++;
        }
    }
    assert(bitsRead == 6400 && differences > 0);
    cout << groups << " recombined positions, " << bitsRead << " binary bits" << endl;
    cout << differences << " individual residuals nonzero, every weighted residual zero" << endl;
}

void carry(const History& p) {
    int seen=0;
    for (int row=59; row<66; ++row) {
        int i=row-59;
        for (int chunk=0; chunk<8; chunk++) {
            P reconstructed(256);
            for (int d=10; d>=0; --d) {
                auto normal = block(p,7,88*row+11*chunk+d);
                auto scaled = block(p,i,88*row+11*chunk+d);
                for (int j=0; j<256; ++j) {
                    Z gap = scaled[j]-8*normal[j];
                    Z decoded = ((gap+44)%8-4-gap)/8;
                    assert(decoded == normal[j]);
                    reconstructed[j] = center(8*reconstructed[j]+decoded);
                }
            }
            auto x = slice(p.earlier,8*(7*128+row)+chunk,256);
            auto y = slice(p.earlier,8*(i*128+row)+chunk,256);
            assert(x == reconstructed);
            for (int j=0; j<256; ++j) {
                assert(y[j] == center(8*x[j]));
                seen += 8*x[j] != y[j];
            }
        }
    }
    assert(seen > 0);
    cout << "14336 words recovered from carries, " << seen << " with modular wrap" << endl;
}

int main(int argc, char** argv) {
    assert(argc == 2);
    P tape = loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size() == 1024 && p.S[0].size() == 6);
    for (int r=1; r<5; r++) assert(p.S[r].empty());
    auto first = slice(p.S2,15,1024*128);
    auto out = linear(p.setup,first,1024,10);
    assert(out.size() == 1280 && !zero(out));
    if (string(argv[1]) == "mixed") mixed(p);
    else carry(p);
}
