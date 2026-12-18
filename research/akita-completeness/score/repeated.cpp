#include "profiles.hpp"
#include "record.hpp"

int main() {
    P tape=loadTape("fixture");
    History base(tape);
    for(int k:{1,2,8}) {
        History p=base;
        repeatBlocks(p,tape,k);
        string name=k==1?"constant":k==2?"alternating":"field";
        saveSource(p,name);
        writeWitness(p,name);
    }
}
