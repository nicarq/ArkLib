#include "project.hpp"
int main(int argc,char** argv){
    assert(argc<=2);
    Data d(loadTape("fixture"));
    ofstream f;
    if(argc==2){f.open(argv[1]);assert(f);}
    if(!Consecutive::recover(d,cout,argc==2?&f:nullptr))return 1;
}
