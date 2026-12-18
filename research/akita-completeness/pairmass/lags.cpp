#include "first.hpp"
#include <vector>

struct Cross {
    I low = 0;
    I leading = 0;
    I rest = 0;
};

Cross compare(const Pair& a, const Pair& b) {
    Cross out;
    const Form zero{};
    for (const auto &left : a) {
        const Form &x = left[0];
        int first = odd(x,zero);
        for (const auto &right : b) {
            int base = min(first,odd(right[0],zero));
            for (int d=0; d<n; ++d) {
                const Form &y = right[d];
                I weight = d%4==0 ? 416 : 384;
                int h = min(base,odd(x,y));
                out.low += weight*1764*attenuation(18*h);
                out.leading += weight*683*(phase(x,1,y,1)+phase(x,1,y,-1))/2;
                I main = 45*(phase(x,2,y,2)+phase(x,2,y,-2));
                I rest = 30*37*(eliminate<false>(x,y)+eliminate<false>(y,x));
                out.rest += weight*main/2+weight*rest;
            }
        }
    }
    return out;
}

int main(int argc,char **argv) {
    assert(argc==4);
    ifstream in(argv[1],ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for (const auto& block : source) for (const auto& cell : block)
        for (int v : cell) assert(abs(v)<=16);
    tables();
    readFees(argv[2]);
    int size = stoi(argv[3]);
    assert(size>0 && 512%size==0);
    vector<Pair> group(size);
    int step = 512/size;
    for (int g=0; g<step; ++g) {
        for (int i=0; i<size; ++i) prepare(group[i],g+i*step);
        for (int i=0; i<size; ++i) for (int j=0; j<i; ++j) {
            Cross cross = compare(group[i],group[j]);
            cout << g+i*step << " " << g+j*step << " " << ceiling(cross.low)
                 << " " << ceiling(cross.leading) << " " << ceiling(cross.rest) << "\n";
        }
        cout.flush();
    }
}
