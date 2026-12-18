#include "profiles.hpp"

void inspectImages(const string& name, const P& tape) {
    ifstream f(name+".bin",ios::binary);
    vector<int8_t> bytes(12*512*128);
    f.read(reinterpret_cast<char*>(bytes.data()), bytes.size());
    assert(f && f.peek()==EOF);
    P s(bytes.begin(),bytes.end());
    ofstream out(name+".energies");
    for (int r=0; r<12; ++r) {
        auto x=slice(s,r,512*128);
        auto y=linear(tape,x,512,8);
        if (r==9) {
            for (int i=0; i<8; ++i) {
                for (int k: {0, 32, 65, 127}) {
                    Z z=0;
                    for (int j=0; j<512; ++j)
                        for (int l=0; l<128; ++l)
                            z+=(l<=k ? 1 : -1)*x[128*j+l]*tape[128*(512*i+j)+(128+k-l)%128];
                    assert(center(z)==y[128*i+k]);
                }
            }
        }
        P logical(7*128*8);
        digits(logical,0,y,32,7,128);
        auto physical=pack(logical);
        Z a=0,b=0;
        for (int i=0; i<int(logical.size()); ++i) {
            a+=(i%4==0 ? 1 : 2)*logical[i]*logical[i];
            b+=physical[i]*physical[i];
            if (i/128%7==6) assert(abs(logical[i])<=2);
        }
        assert(a==b);
        out<<a<<'\n';
    }
    assert(out.good());
}

int main() {
    P tape=loadTape("fixture");
    History base(tape);
    for (int k: {1,2,8}) {
        History p=base;
        repeatBlocks(p,tape,k);
        string name=k==1 ? "constant" : k==2 ? "alternating" : "field";
        writeWitness(p,name);
        inspectImages(name,tape);
    }
}
