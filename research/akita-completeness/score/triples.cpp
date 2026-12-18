#include "rotations.hpp"
#include <limits>

using Word = uint64_t;
constexpr int words=width/64;
struct Residues {
    Word parity[words]{};
    Word next[words]{};
};
static Residues rows[257];

void encode(int index,const Form& data) {
    auto& row=rows[index];
    for(int h=0;h<words;h++) {
        Word p=0,q=0;
        for(int i=0;i<64;i++) {
            unsigned x=static_cast<unsigned>(data[h*64+i]);
            p|=Word(x&1)<<i;
            q|=Word((x>>1)&1)<<i;
        }
        row.parity[h]=p;
        row.next[h]=q;
    }
}

inline int ones(Word v) {
    return __builtin_popcountll(v);
}

int distance(int i,int j,int k) {
    const auto &a=rows[i],&b=rows[j],&c=rows[k];
    int costs[10]{};
    for(int h=0;h<words;h++) {
        Word x=a.parity[h],y=b.parity[h],z=c.parity[h];
        Word l=a.next[h],m=b.next[h],n=c.next[h];
        Word p=x^y, t=l^m^(x&y), u=t^n^(p&z);
        Word q=x^z, v=l^n^(x&z);
        Word all=p^z;
        costs[0]+=4*ones(all);
        costs[1]+=ones(x)+4*ones(~x&(l^y^z));
        costs[2]+=ones(p)+4*ones(~p&(t^z));
        costs[3]+=ones(p)+4*ones(~p&(t^z^y));
        costs[4]+=ones(q)+4*ones(~q&(v^y));
        costs[5]+=ones(q)+4*ones(~q&(v^y^z));
        costs[6]+=ones(all)+4*ones(~all&u);
        costs[7]+=ones(all)+4*ones(~all&(u^y));
        costs[8]+=ones(all)+4*ones(~all&(u^z));
        costs[9]+=ones(all)+4*ones(~all&(u^y^z));
    }
    return *min_element(begin(costs),end(costs));
}

int leastDistance(int r) {
    prepare(current,r);
    for(int i=0;i<2;i++) for(int d=0;d<n;d++) encode(2*d+i,current[i][d]);
    int least=numeric_limits<int>::max();
    for(int i=0;i<2;i++) {
        least=min(least,distance(i,256,256));
        for(int j=0;j<256;j++) if(j!=i) {
            for(int k=j+1;k<=256;k++) if(k!=i) least=min(least,distance(i,j,k));
        }
    }
    return least;
}

int main(int argc,char** argv) {
    assert(argc==2);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for(const auto& block:source) for(const auto& cell:block)
        for(int v:cell) assert(-16<=v && v<=16);
    for(int i=0;i<512;i++) cout<<i<<" "<<leastDistance(i)<<"\n";
}
