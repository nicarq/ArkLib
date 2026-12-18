#include "profiles.hpp"
#include "large.hpp"

void verifyRow(const History& p,int r) {
    for(int cell=0;cell<128;++cell){
        int group=cell/16, digit=cell/2%8, half=cell%2;
        P raw(128);
        for(int i=0;i<128;i++){
            Z x=center(p.T[r*2048+256*group+128*half+i]);
            if(x>7*((Z(1)<<32)-1)/15) x-=q;
            for(int d=0;d<=digit;d++){
                raw[i]=((x+8)&15)-8;
                x=(x-raw[i])/16;
            }
        }
        assert(pack(raw)==slice(p.S2,15808+128*r+cell,128));
    }
}

void report(const History& p,const string& name) {
    for(int r=4;r<=108;r++) if(r<=60||r>=68) verifyRow(p,r);
    assert(mod(Wide(ii)*ii)==q-1);
    array<int,7> early;
    early.fill(9);
    for(Z sigma:{ii,-ii}){
        Large::root=sigma;
        for(int b=16;b<=28;b++){
            if(b==23) continue;
            Large::Basis basis;
            for(int r=8*b-124;r<=8*b-116;r++){
                vector<Large::K> row(11);
                for(const auto& [j,x]:p.S[r]){
                    if(j<11) row[j]=Large::project(x,0);
                }
                basis.insert(row);
            }
            if(b<23) early[b-16]=min(early[b-16],int(basis.rows.size()));
            else assert(basis.rows.size()==9);
        }
    }
    cout << name << " verified " << (57+41)*128 << " cells and ten late ranks of 9. Early minima";
    for(auto rank:early) cout << " " << rank;
    cout << endl;
}

int main(int argc,char** argv) {
    assert(argc==2);
    P tape=loadTape("fixture");
    History base(tape);
    string name=argv[1];
    if(name=="periodic"){
        for(int k:{1,2,8}){
            History p=base;
            repeatBlocks(p,tape,k);
            report(p,k==1?"constant":k==2?"alternating":"field");
        }
    } else {
        assert(name=="two"||name=="repeat"||name=="separate");
        report(base,name);
    }
}
