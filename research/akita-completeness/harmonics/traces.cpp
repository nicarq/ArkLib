#include "rotations.hpp"

using Wide=__uint128_t;
static int gram[256][256];

int weight(int i) {
    return i%4==0 ? 1 : 2;
}

void printWide(Wide v) {
    if (v>=10) printWide(v/10);
    cout<<int(v%10);
}

void traces(int r) {
    prepare(current,r);
    for(int a=0;a<2;a++) for(int b=0;b<2;b++) for(int d=0;d<n;d++){
        int c=dot(current[a][0],current[b][d]);
        for(int j=0;j<n;j++){
            int i=j+n*a,k=(j+d)%n+n*b;
            gram[i][k]=j+d<n ? c : -c;
        }
    }
    I second=0;
    Wide fourth=0;
    for(int i=0;i<256;i++){
        if(i%n>=4) continue;
        for(int k=0;k<256;k++) {
            I v=0;
            for(int j=0;j<256;j++) v+=I(gram[i][j])*gram[k][j]*weight(j);
            I w=32*weight(i)*weight(k);
            second+=w*gram[i][k]*gram[i][k];
            fourth+=Wide(w)*Wide(abs(v))*Wide(abs(v));
        }
    }
    assert(fourth<=Wide(second)*second);
    cout<<r<<" "<<second<<" ";
    printWide(fourth);
    cout<<"\n";
}

int main(int argc,char** argv) {
    assert(argc==2);
    ifstream in(string(argv[1])+".source",ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for(const auto& block:source) for(const auto& cell:block)
        for(int v:cell) assert(-16<=v && v<=16);
    for(int r=0;r<512;r++) traces(r);
}
