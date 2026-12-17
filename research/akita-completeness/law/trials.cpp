#include "response.hpp"
template<typename T>void readData(vector<T>& v){
    cin.read(reinterpret_cast<char*>(v.data()),v.size()*sizeof(T));
    assert(cin);
}
template<typename T> void dump(const string& path,const vector<T>& v){
    ofstream f(path,ios::binary);
    f.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(T));
    assert(f);
}
int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    assert(argc>=3);
    Law L(stoi(argv[1]));
    auto n=stoi(argv[2]);
    vector<uint32_t> u(L.words()+32);
    vector<uint8_t> coins(17*12*4096);
    cout<<"trial,energy,mintrace,maxtrace,maxcolumn,firstW,firstMin,firstMax,attempt,selectedW,low,high,selectedMin,selectedMax\n";
    for(int t=0;t<n;t++){
        readData(u);readData(coins);
        auto S=L.source(u);
        Trace a(S);
        Small x(S.begin(),S.end()),z(512*128);
        if(t<8)L.checkActual(S);
        auto first=proposal(x,coins.data(),z);
        if(!t && argc>3){
            string d=argv[3];
            dump(d+"/first",L.p.earlier);
            dump(d+"/s2",L.p.S2);dump(d+"/setup",L.p.setup);dump(d+"/t",L.raw);
            dump(d+"/s3",S);dump(d+"/z",z);dump(d+"/coins",coins);
        }
        auto last=first;
        int i=1;
        while(i<4096&&!last.passed()){
            last=proposal(x,coins.data()+i*12*17,z);
            i++;
        }
        if(!last.passed()){i=0;last=Score{};}
        cout<<t<<","<<a.energy<<","<<a.lo<<","<<a.hi<<","<<a.worst<<","
            <<first.W<<","<<first.left<<","<<first.right<<","<<i<<","
            <<last.W<<","<<last.low<<","<<last.high<<","<<last.left<<","<<last.right<<endl;
    }
}
