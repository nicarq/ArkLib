#include "model/moving/history.hpp"

int main() {
    const auto tape=loadTape("fixture");
    History p(tape);
    assert(p.input.blocks.size()==9);
    const int j=p.input.entries.front().k;
    int count[13]={};
    int peak=0;
    for(int i=0;i<9;i++){
        const int x=68+i;
        assert(p.input.entries[i].k==j);
        assert(slice(p.earlier,i,2048)==slice(tape,j,2048));
        assert(p.S[x].size()==11);
        int first=16768+11*p.input.entries[i].b-256*x;
        int pivot=-1;
        for(const auto& [col,v]:p.S[x]){
            assert(first<=col&&col<first+11);
            if(col!=j&&!zero(v))pivot=col;
        }
        assert(pivot>=0);
        for(int z=68;z<=76;z++)if(z!=x){
            for(const auto& [col,v]:p.S[z])assert(col!=pivot||zero(v));
        }
        assert(!zero(slice(p.T,x,2048)));
    }
    for(int r=0;r<1024;r++){
        int available=0;
        int active=0;
        for(int b=16;b<=28;b++){
            if(b==23) continue;
            int x=(1024*b+r-15808)/128;
            bool live=false;
            for(const auto& [col,v]:p.S[x])live|=!zero(v);
            available+=live;
            bool filled=!zero(slice(p.S2,1024*b+r,128));
            assert(!filled||live);
            active+=filled;
        }
        assert(available>=1&&available<=2);
        peak=max(peak,available);
        count[active]++;
    }
    cout<<"rank one, root column "<<j<<", largest number of available blocks "<<peak<<endl;
    cout<<"candidate cells with zero, one, two nonzero packed values "<<count[0]<<" "
        <<count[1]<<" "<<count[2]<<endl;
    int below=0;
    for(int r=0;r<1024;r++){
        int active=0;
        for(int b=0;b<30;b++){
            bool ok=false;
            for(int i=0;i<128;i++)ok|=((p.S2[128*(1024*b+r)+i]&7)!=0);
            active+=ok;
        }
        below+=active<19;
    }
    cout<<below<<" cells below the necessary activity on this particular draw"<<endl;
}
