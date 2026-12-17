#include "score.hpp"
bool certifyLow(Data& d){
    int pair=3,groups=255;
    set<std::pair<int,int>> paid;
    for(int step=0;step<8;step++){
        bool done=false;
        for(int phase=0;phase<2&&!done;phase++)for(int g:{2,1,3,0,5,4,7,6})if((groups>>g)&1){
            vector<int> choices={-1};
            if(phase){
                choices={109};
                vector<std::pair<int,int>> ranked;
                for(int b=0;b<109;b++){
                    int n=0;
                    for(auto& [j,x]:d.a.p.S[b])if(j/32==g&&!zero(x))n++;
                    if(n>=2)ranked.emplace_back(-n,b);
                }
                sort(ranked.begin(),ranked.end());
                for(auto& [neg,b]:ranked)choices.push_back(b);
            }
            for(int released:choices){
                for(int strategy=0;strategy<6;strategy++){
                    Local s(d,g,strategy%3,strategy>=3,paid,pair,released);
                    if(s.dim>4200||!s.prepare())continue;
                    if(g>=4&&g<=5&&s.dim>=4095&&s.slack()<=4)continue;
                    int rank=s.solve(nullptr);
                    s.report(rank);
                    if(rank!=s.dim||s.slack()<4)continue;
                    s.record(paid);
                    pair&=~s.extras;
                    groups&=~(1<<g);
                    done=true;
                    break;
                }
                if(done)break;
            }
            if(done)break;
        }
        if(!done)break;
    }
    cout<<"left "<<groups<<" "<<pair<<endl;
    return !groups&&!pair;
}

int main(int argc,char** argv){
    assert(argc==1||(argc==2&&string(argv[1])=="--projection"));
    Data d(loadTape("fixture"));
    ofstream proof("certificate");
    assert(proof);
    if(!Consecutive::recover(d,cout,&proof))return 2;
    proof.close();
    summary(d.a,"score.json");
    if(argc==2)return 0;
    return certifyLow(d)?0:1;
}
