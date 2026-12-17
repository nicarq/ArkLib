#include "record.hpp"

void saveWindows(const History& p,const string& name){
    saveSource(p,name);
    ofstream out(name+".windows");
    for(int r=0;r<109;r++){
        bool fixed=false,live=false;
        for(const auto& [j,x]:p.S[r])if(!zero(x)){
            live=true;
            if(256*r+j<16768)fixed=true;
        }
        out<<r<<" "<<fixed<<" "<<live;
        for(int k=0;k<8;k++)out<<" "<<!zero(slice(p.T,8*r+k,256));
        out<<"\n";
    }
    assert(out.good());
}
