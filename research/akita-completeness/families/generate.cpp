#include "directions.hpp"
int main(int argc,char** argv) {
    assert(argc==2);
    string name=argv[1];
    auto tape=loadTape("fixture");
    History p(tape);
    repeatBlocks(p,tape,Earlier::patterns(name));
    Earlier::dumpSource(p,name+".source");
    Earlier::save(Earlier::shortDirections(p),name+".directions");
}
