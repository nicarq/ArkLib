#include "model/moving/history.hpp"
#include "large.hpp"

int main(){
    const P tape=loadTape("fixture");
    const History h(tape);
    if(h.input.entries.empty()){
        assert(zero(h.T)&&zero(h.S2)&&zero(h.Z)&&zero(h.E));
        for(const auto& row:h.S)assert(row.empty());
        cout<<"zero root, all 30 physical blocks and the response and opening vanish"<<endl;
        return 0;
    }
    assert(h.input.entries.size()==99);
    int counts[3]={};
    for(int i=0;i<99;i++){
        auto [index,k,s]=h.input.entries[i];
        assert(k>=0&&k<3&&s==1);
        assert(slice(h.earlier,i,2048)==slice(tape,k,2048));
        counts[k]++;
        assert(h.input.blocks[i]==index);
    }
    for(int c:counts)assert(c>0);
    int checks=0;
    for(int r=68;r<=100;r++){
        assert(h.S[r].size()==33);
        for(int u=0;u<128;u++){
            P raw(128);
            for(int i=0;i<128;i++){
                Z x=center(h.T[2048*r+256*(u/16)+128*(u%2)+i]);
                if(x>7*((Z(1)<<32)-1)/15)x-=q;
                for(int d=0;d<=u/2%8;d++){
                    raw[i]=((x+8)&15)-8;
                    x=(x-raw[i])/16;
                }
            }
            assert(pack(raw)==slice(h.S2,15808+128*r+u,128));
            checks++;
        }
    }
    assert(mod(Wide(ii)*ii)==q-1);
    for(Z sigma:{ii,-ii}){
        Large::root=sigma;
        for(int t=0;t<4;t++){
            Large::Basis basis;
            for(int y=0;y<9;y++){
                vector<Large::K> row(11);
                for(const auto& [j,x]:h.S[68+8*t+y]){
                    assert(j>=3);
                    if(22<=j&&j<33)row[j-22]=Large::project(x,0);
                }
                assert(basis.insert(row));
            }
            assert(basis.rows.size()==9);
        }
    }
    cout<<"root rank three on the first three tape columns, 99 active images"<<endl;
    cout<<checks<<" packed cells, eight nine-row ranks after fixing the first three tape columns"<<endl;
}
