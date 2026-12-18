#include "tools.hpp"
#include "record.hpp"

int main(int argc, char** argv) {
    assert(argc==2);
    const string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    saveSource(p,name);
    ofstream file(name+".images");
    for (int b=0;b<30;b++) {
        auto t=linear(p.setup,slice(p.S2,b,1024*128),1024,10);
        P data(80*128);
        digits(data,0,t,16,8,128);
        auto packed=pack(data);
        for (int cell=0;cell<80;cell++) {
            Z norm=0, weighted=0;
            for (int i=128*cell;i<128*(cell+1);i++) {
                norm+=packed[i]*packed[i];
                weighted+=(i%4 ? 2 : 1)*data[i]*data[i];
            }
            assert(norm==weighted);
            file<<norm<<"\n";
        }
    }
    assert(file.good());
}
