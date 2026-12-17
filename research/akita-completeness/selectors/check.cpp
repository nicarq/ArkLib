#include "minors.hpp"
int main(int argc,char** argv){
    assert(argc==2);
    auto tape=loadTape(argv[1]);
    History p(tape);
    auto active=blocks(p);
    cout<<"active";for(int b:active)cout<<" "<<b;cout<<endl;
    for(auto v:{p.e0,p.e1,p.e2,p.d0,p.d1,p.q1})cout<<count_if(v.begin(),v.end(),[](Z x){return x!=0;})<<" ";
    cout<<endl;
    for(auto e:{ii,q-ii}){
        root=e;
        highRank(p,active);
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
