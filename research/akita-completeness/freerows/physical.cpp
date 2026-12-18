#include "windows.hpp"
#include <map>

using Word=__uint128_t;
using Labels=array<int,1024>;

void certify(const History& h,const Labels& labels,const P& tape,bool paired) {
    map<int,int> tag;
    int varying=-1;
    for(auto [b,k,s]:h.input.entries) {
        if(k==45) varying=b;
        if(k>=1410&&k<=2433) {
            assert(s==1);
            assert(tag.emplace(b,k).second);
        }
    }
    assert(varying>=0 && tag.size()==1024);
    P x(2048);
    x[1]=1;
    assert(slotAt(h,1,14)==convolution(h.mask(0,varying),x));
    set<int> distinct;
    for(int i=0;i<1024;i++) {
        assert(h.input.blocks[i]==i && tag.at(i)==tag.at(labels[i]));
        assert(slice(h.earlier,i,2048)==slice(h.earlier,labels[i],2048));
        distinct.insert(tag.at(i));
    }
    assert(distinct.size()==1003 && !zero(h.e0) && !zero(h.d0) && !zero(h.d1));
    for(int k=0;k<2048;k++) {
        Z sum=0;
        for(auto [b,c,s]:h.input.entries) if(b==varying)
            sum+=s*(c==45?(k?tape[2048*c+k-1]:-tape[2048*c+2047]):tape[2048*c+k]);
        assert(center(sum)==h.earlier[2048*varying+k]);
    }
    if(paired) {
        for(int j=53;j<256;j++) assert(slotAt(h,66,j)==slotAt(h,77,j));
        int unequal=0;
        for(int j=27;j<47;j++) unequal+=slotAt(h,66,j)!=slotAt(h,77,j);
        assert(unequal);
        cout<<"Rows 66 and 77 agree on all 203 repair slots and differ on "<<unequal<<" targets\n";
    }
}

Word binary(const P& p) {
    Word word=0;
    for(int k=0;k<128;k++) word|=(Word(p[16*k]&1)<<k);
    return word;
}

int weight(Word x,int filter) {
    Word out=0;
    for(int k=0;k<8;k++) if((filter>>k)&1)
        out^=k?(x<<k)|(x>>(128-k)):x;
    return __builtin_popcountll(out)+__builtin_popcountll(out>>64);
}

void circuits(const History& h) {
    for(int j=385;j<406;j++) {
        P sum(2048);
        int i=j;
        for(;i+21<1024;i+=21) {
            assert(h.input.blocks[i]==i);
            for(int k=0;k<2048;k++) sum[k]+=h.earlier[2048*i+k];
        }
        assert(h.input.blocks[i]==i);
        for(int k=0;k<2048;k++) assert(center(sum[k])==h.earlier[2048*i+k]);
    }
    cout<<"All 21 image sums reconstructed across 639 participating rows\n";
}

int main(int argc,char** argv) {
    assert(argc==2);
    string name=argv[1];
    ifstream plan(name+".plan");
    Labels labels;
    for(auto& v:labels) assert(plan>>v);
    auto tape=loadTape("fixture");
    History h(tape);
    windows(h);
    if(name=="circuits") circuits(h);
    else certify(h,labels,tape,name=="paired");
    vector<P> masks;
    for(int x=0;x<110;x++) masks.push_back(h.mask(1,x));
    int columns=0,minimum=17*128,merged=0;
    set<int> unique;
    int j;
    while(plan>>j) {
        assert(unique.insert(j).second);
        map<pair<int,int>,vector<int>> blocks;
        for(int x=0;x<110;x++) {
            int s=256*x+j-16768;
            if(s>=0&&s<11264) blocks[{labels[s/11],s%11}].push_back(x);
            else blocks[{-1,x}].push_back(x);
        }
        set<int> chosen;
        for(int k=0;k<17;k++) {
            int x;
            assert(plan>>x && 66<=x && x<=108 && chosen.insert(x).second);
        }
        P all(2048);
        vector<Word> supports;
        for(const auto& [key,indices]:blocks) {
            P z=slotAt(h,indices.front(),j),mask(2048);
            int selected=0;
            for(int x:indices) {
                assert(z==slotAt(h,x,j));
                selected+=chosen.count(x);
                for(int i=0;i<2048;i+=16) mask[i]+=masks[x][i];
            }
            if(selected) {
                assert(selected==1);
                supports.push_back(binary(mask));
                merged+=indices.size()>1;
            }
            if(zero(z)) continue;
            for(int shift=0;shift<2048;shift+=16) if(mask[shift])
                for(int k=0;k<2048;k++) all[(k+shift)%2048]+=(k+shift<2048?1:-1)*mask[shift]*z[k];
        }
        assert(supports.size()==17);
        for(int f=1;f<256;f++) {
            int w=0;
            for(auto m:supports) w+=weight(m,f);
            minimum=min(minimum,w);
        }
        assert(all==slice(h.resp,j,2048));
        for(auto& x:all) x=((x+8)&15)-8;
        assert(pack(all)==slice(h.S2,3*j,2048));
        columns++;
    }
    assert(plan.eof() && columns==180 && minimum>=397);
    assert((name=="circuits")==(merged==0));
    cout<<name<<" recombined low cells "<<columns*16<<", merged anchors "<<merged
        <<", minimum joint weight "<<minimum<<"\n";
}
