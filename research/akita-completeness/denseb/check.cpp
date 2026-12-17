#include "minors.hpp"
int main(int argc,char** argv){
    assert(argc==3);
    auto tape=loadTape(argv[1]);
    History p(tape,stoi(argv[2]));
    auto active=blocks(p);
    assert(active==vector<int>({0,1,2,3,4,5,6,7,8,9,10,11,15,16,17,18,19,20,21,22,25,26,27,28,29}));
    for(auto e:{ii,q-ii}){
        root=e;
        highImages(p,active);
        P u(128);
        for(int j=0;j<128;j++)u[j]=p.mask(1,109)[16*j];
        Field::inverse(project(u,0));
    }
    for(int r:{7,1,4,2,3})minor(p,r,active);
    for(int r:{0,6,5}){
        auto cert=Kernel::certify(p,r,active);
        capacities(p,cert,active,r);
    }
}
