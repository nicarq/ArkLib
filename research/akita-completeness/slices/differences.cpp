#include "pairs.hpp"

pair<int,int> minima(int r) {
    prepare(r);
    int two=3840,four=3840;
    for(int i=0;i<2;i++){
        for(int a=1;a<=128;a++){
            two=min(two,count(rows[i],rows[i+a]));
            if(a>64)continue;
            Bits x;
            for(int j=0;j<60;j++)x[j]=rows[i][j]^rows[i+a][j];
            for(int b=2*a;b<=256-2*a;b++){
                Bits y;
                for(int j=0;j<60;j++)y[j]=x[j]^rows[(i+b)%256][j];
                for(int c=b+a;c<=256-a;c++)four=min(four,count(y,rows[(i+c)%256]));
            }
        }
    }
    return {two,four};
}

int main(int argc,char** argv){
    assert(argc==2);
    ifstream in(argv[1],ios::binary);
    in.read(reinterpret_cast<char*>(source),sizeof source);
    assert(in && in.get()==EOF);
    for(auto& block:source)for(auto& x:block){
        int first=x[0];
        for(int j=0;j<127;j++)x[j]=(x[j]^x[j+1])&1;
        x[127]=(x[127]^first)&1;
    }
    for(int r=0;r<512;r++){
        auto [two,four]=minima(r);
        cout<<r<<" "<<two<<" "<<four<<"\n";
    }
}
