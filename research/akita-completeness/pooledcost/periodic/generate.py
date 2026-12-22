from pathlib import Path
import os

root = Path(os.environ["SRC"])
history = (root / "moving/history.hpp").read_text()
profile = (root / "reference/profiles.cpp").read_text()


def segment(source, start, finish):
    return source[source.index(start) : source.index(finish, source.index(start))]


def replace_once(source, old, new):
    assert source.count(old) == 1
    return source.replace(old, new)


sample = """#include <map>
#include "moving/history.hpp"

bool inRange(const P& x, Z low, Z high){
    return all_of(x.begin(),x.end(),[=](Z v){return low<=v && v<=high;});
}

struct Sample : Prefix {
    Opening::Coins coins;
    bool pass0=false,pass1=false,pass2=false;
"""
sample += segment(history, "    P e0,e1,e2", "    void first(")
sample += segment(history, "    void secondLevel()", "    explicit History")
sample += "};\n"
sample += segment(profile, "void appendSlots", "set<int> loadSet")
sample += segment(profile, "void writeWitness", "P shifted(")
sample = sample.replace("History&", "Sample&")
sample = replace_once(
    sample,
    "digits(Z,0,z,16,3,128);",
    """pass2=inRange(z,-2184,1911);
        if(!pass2)for(auto& x:z)x=((x+2184)%4096+4096)%4096-2184;
        digits(Z,0,z,16,3,128);""",
)
sample = replace_once(
    sample,
    "digits(S2,0,resp,16,3,2048);",
    """pass1=inRange(resp,-2184,1911);
        if(!pass1)return;
        digits(S2,0,resp,16,3,2048);""",
)
sample = replace_once(
    sample,
    "int patterns){",
    """Z value){
    constexpr int patterns=1;""",
)
sample = replace_once(sample, "P x(2048,1);", "P x(2048,value);")
sample = replace_once(
    sample,
    "for(int b=a;b<1024;b+=patterns){",
    """for(int j=0;j<256;j++)assert(partial[j]==(j<64?value:0));
        for(int b=a;b<1024;b+=patterns){""",
)
sample = replace_once(
    sample,
    "digits(response,0,z,8,6,2048);",
    """p.pass0=inRange(z,-149796,112347);
    if(!p.pass0)return;
    digits(response,0,z,8,6,2048);""",
)
sample = replace_once(
    sample, ",bool original=true){\n    if(original)certify(p,name);", " ){"
)
sample = "\n".join(
    line
    for line in sample.splitlines()
    if not any(
        text in line for text in ("mt19937_64 rng", "if(patterns==", "cout<<name")
    )
)
sample += """
bool nonzeroFactor(const Opening::Coins& coins){
    using namespace Opening;
    array<Ext,4> state={one};
    for(int k=0;k<20;k++){
        const auto t=coins.coords[58+k],r=coins.coords[80+k];
        const auto tc=plusE(one,scale(t,-1)),rc=plusE(one,scale(r,-1));
        array<Ext,4> next{};
        for(int i=0;i<4;i++){
            Ext basis{};
            basis[i]=1;
            const auto lo=mul(basis,tc),hi=mul(basis,t);
            for(int j=0;j<4;j++){
                const auto step=plusE(scale(rc,lo[j]),scale(r,hi[j]));
                next[j]=plusE(next[j],mul(state[i],step));
            }
        }
        state=next;
    }
    Ext out{};
    auto eta=coins.eq(78,2);
    for(int i=0;i<4;i++)out=plusE(out,mul(state[i],eta[i]));
    return out!=Ext{};
}

int main(int argc,char** argv){
    assert(argc==3);
    const Z value=center(stoll(argv[1]));
    const string name=argv[2];
    Sample p;
    p.masks.resize(65536+140*128);
    ifstream masks("masks",ios::binary);
    masks.read(reinterpret_cast<char*>(p.masks.data()),p.masks.size());
    assert(masks&&masks.peek()==EOF);
    const P tape=loadTape("fixture");
    copy_n(tape.begin(),p.setup.size(),p.setup.begin());
    repeatBlocks(p,tape,value);
    const bool factor=nonzeroFactor(p.coins);
    ofstream flags(name+".status");
    flags<<p.pass0<<" "<<p.pass1<<" "<<factor<<" "<<p.pass2<<endl;
    if(!p.pass1)return 0;
    ofstream out(name+".s2",ios::binary);
    for(auto x:p.S2){
        assert(abs(x)<=16);
        out.put(char(int8_t(x)));
    }
    assert(out.good()&&out.tellp()==30*1024*128);
    writeWitness(p,name);
}
"""
Path("sample.cpp").write_text(sample)
