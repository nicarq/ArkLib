#include "model/moving/history.hpp"

P slotAt(const History& h,int r,int j) {
    for (const auto& [col,x] : h.S[r]) if (j==col) return x;
    return P(2048);
}

void windows(const History& h) {
    for (Z sign : {ii,q-ii}) {
        Field::root=sign;
        for (int r0=33;r0<36;r0++) for (int start : {16,80}) {
            Field::Basis basis;
            for (int r=r0;r<57;r+=3) {
                vector<Field::K> row;
                for (int j=start;j<start+48;j++) {
                    auto x=slotAt(h,r,j);
                    if ((256*r+j)%6) {
                        assert(zero(x));
                        continue;
                    }
                    P y(128);
                    for (int i=0;i<2048;i++) {
                        if (i%32) assert(!x[i]);
                        else y[i/16]=x[i];
                    }
                    row.push_back(Field::project(y,0));
                }
                assert(row.size()==8 && basis.insert(row));
            }
        }
    }
    assert(!zero(slotAt(h,57,0)));
    for (int r=0;r<60;r++) if (r<33 || r>56) {
        for (const auto& [j,x] : h.S[r]) {
            assert(!(16<=j && j<64) && !(80<=j && j<128));
            assert(j%64<27 || j%64>=47);
            assert(!zero(x));
        }
    }
    cout<<"Twelve projected minors and the protected columns pass\n";
}

void support(const History& h) {
    int smallest=128;
    for (int r=66;r<=108;r++) {
        auto mask=h.mask(1,r);
        __uint128_t code=0;
        for (int k=0;k<128;k++) {
            assert(abs(mask[16*k])<=1);
            code|=__uint128_t(abs(mask[16*k]))<<k;
        }
        for (int word=1;word<256;word++) {
            __uint128_t product=0;
            for (int d=0;d<8;d++) if ((word>>d)&1)
                product^=d ? (code<<d)|(code>>(128-d)) : code;
            int weight=__builtin_popcountll(product)+__builtin_popcountll(product>>64);
            smallest=min(smallest,weight);
        }
    }
    assert(smallest>=8);
    cout<<"Minimum binary weight on the L1 tape "<<smallest<<"\n";
}

void reassemble(const History& h,int missing) {
    assert(h.input.entries.size()==size_t(missing ? 1623 : 1025));
    int repeated=0;
    auto shared=slice(h.earlier,1023,2048);
    for (int i=0;i<1023;i++) {
        bool same=slice(h.earlier,i,2048)==shared;
        assert(same==(i<missing-10 || i>=max(1013,1023-missing)));
        repeated+=same;
    }
    assert(repeated==missing);
    int count=0;
    for (int j=0;j<256;j++) {
        if (128<=j && j<195) continue;
        P sum(2048);
        for (int r=0;r<110;r++) {
            auto x=slotAt(h,r,j);
            if (zero(x)) continue;
            auto mask=h.mask(1,r);
            for (int k=0;k<2048;k+=16) if (mask[k])
                for (int t=0;t<2048;t++) sum[(t+k)%2048]+=(t+k<2048?1:-1)*mask[k]*x[t];
        }
        assert(sum==slice(h.resp,j,2048));
        for (Z& z : sum) z=((z+8)&15)-8;
        auto low=pack(sum);
        assert(low==slice(h.S2,3*j,2048));
        count++;
    }
    assert(count==189);
    int zeros=28;
    for (int r=0;r<512;r++) {
        int total=0;
        for (int b=15;b<29;b++) for (int side : {0,512}) {
            int p=1024*b+r+side;
            if (p>=15808 && h.S[(p-15808)/128].empty()) total++;
        }
        zeros=min(zeros,total);
    }
    if (!missing) assert(zeros>=7);
    cout<<"Repeated images "<<missing<<", low cells reconstructed "<<count*16
        <<", minimum zero rows "<<zeros<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==2);
    int missing=stoi(argv[1]);
    History h(loadTape("fixture"));
    windows(h);
    support(h);
    reassemble(h,missing);
}
