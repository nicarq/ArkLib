#include <array>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using Blocks=bitset<1024>;
using Slots=bitset<256>;
using Mass=unsigned long long;
using Table=array<array<array<Mass,160>,160>,10>;
struct Candidate{
    int label;
    Slots h;
    Blocks conflicts;
};
array<Table,4> stats{};
int main(){
    array<Blocks,256> read{};
    Blocks potential;
    vector<Candidate> choices;
    for(int b=0;b<1024;b++){
        for(int a=0;a<11;a++)for(int h:{11*(b%128)+a,(11*b+a)/8})if(h<256)read[h].set(b);
    }
    for(int b=0;b<1024;b++){
        pair<int,int> best={0,-1};
        for(int a=0;a<11;a++){
            int x=(11*b+a)/8,h=x%256;
            int width=0;
            for(int j=0;j<11;j++)width+=((11*b+j)/8==x);
            if(x>=256&&h>=32&&!read[h][b]&&width>=6)best=max(best,{width,h});
            x=16768+11*b+a;
            h=x%256;
            if(x<69*256&&h>=32&&!read[h][b])best=max(best,{9,h});
        }
        if(best.first==0)continue;
        int h=best.second;
        choices.push_back({b,Slots().set(h),read[h]});
        potential.set(b);
    }
    auto record=[&](int n,const Slots& h,const Blocks& conflict){
        auto x=(conflict&potential).count();
        auto y=conflict.count()-x;
        stats[n].at(h.count()).at(x).at(y)++;
    };
    for(const auto& a:choices){
        record(1,a.h,a.conflicts);
        for(const auto& b:choices){
            if(b.label>=a.label)break;
            if(a.conflicts[b.label]||b.conflicts[a.label])continue;
            auto u=a.h|b.h;
            auto f=a.conflicts|b.conflicts;
            record(2,u,f);
            for(const auto& c:choices){
                if(c.label>=b.label)break;
                if(f[c.label]||c.conflicts[b.label]||c.conflicts[a.label])continue;
                record(3,u|c.h,f|c.conflicts);
            }
        }
    }
    for(int i=1;i<=3;i++)
        for(int h=0;h<10;h++)for(int x=0;x<160;x++)for(int y=0;y<160;y++)
            if(auto v=stats[i][h][x][y])cout<<i<<" "<<h<<" "<<x<<" "<<y<<" "<<v<<"\n";
}
