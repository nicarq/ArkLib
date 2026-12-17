#include "response.hpp"
using Field::times;
using Field::null;
using Field::inverse;
P read(const string& name,int n){
    P x(n);
    ifstream f(name,ios::binary);
    f.read(reinterpret_cast<char*>(x.data()),sizeof(Z)*n);
    assert(f && f.peek()==EOF);
    return x;
}
void write(const string& name,const P& x){
    ofstream f(name,ios::binary);
    f.write(reinterpret_cast<const char*>(x.data()),x.size()*sizeof(Z));
    assert(f);
}
void subtract(K& a,const K& b){
    for(int i=0;i<64;i++)a[i]=minusq(a[i],b[i]);
}
vector<K> resolve(vector<vector<K>> matrix,vector<K> rhs){
    int rows=matrix.size(),n=matrix.at(0).size();
    assert(rhs.size()==matrix.size());
    vector<int> pivots;
    int i=0;
    for(int j=0;j<n && i<rows;j++){
        int k=i;
        while(k<rows && null(matrix[k][j]))k++;
        if(k==rows)continue;
        swap(matrix[k],matrix[i]);swap(rhs[k],rhs[i]);
        auto v=inverse(matrix[i][j]);
        for(int l=j;l<n;l++)matrix[i][l]=times(v,matrix[i][l]);
        rhs[i]=times(v,rhs[i]);
        for(k=i+1;k<rows;k++){
            auto t=matrix[k][j];
            if(null(t))continue;
            for(int l=j;l<n;l++)subtract(matrix[k][l],times(t,matrix[i][l]));
            subtract(rhs[k],times(t,rhs[i]));
        }
        pivots.push_back(j);++i;
    }
    for(int l=i;l<rows;l++)assert(null(rhs[l]));
    vector<K> out(n);
    for(int l=i-1;l>=0;l--){
        int p=pivots[l];
        auto v=rhs[l];
        for(int j=p+1;j<n;j++)subtract(v,times(matrix[l][j],out[j]));
        out[p]=v;
    }
    return out;
}
P combine(const K& a,const K& b){
    P x(128);
    for(int i=0;i<64;i++){
        x[i]=center(Wide(a[i]+b[i])*inv(2));
        x[i+64]=center(Wide(a[i]-b[i])*inv(mod(2*ii)));
    }
    return x;
}
template<typename Build> void extend(P& setup,const vector<int>& cols,Build build){
    root=ii;
    auto plus=build();
    root=q-ii;
    auto minus=build();
    for(int j=0;j<int(cols.size());j++){
        P x=combine(plus.at(j),minus.at(j));
        int k=cols[j]*128;
        for(int h=0;h<128;h++)setup[k+h]=center(setup[k+h]+x[h]);
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    string path=string(argv[2])+"/";
    Law law(stoi(argv[1]));
    auto s=law.p.setup;
    P t=read(path+"t",300*128),d(2400*128);
    digits(d,0,t,16,8,128);
    vector<int> common;
    for(int j=0;j<1024;j+=4){
        bool ok=true;
        for(int i=5;i<10;i++)if(!randomSlot(i*64+j/16))ok=false;
        if(ok)common.push_back(j);
    }
    for(int i=5;i<10;i++){
        vector<int> cols;
        for(int j:common)cols.push_back(i*1024+j);
        extend(s,cols,[&](){
            vector<vector<K>> m;
            vector<K> y;
            for(int b:law.active){
                vector<K> row;
                for(int j:common)row.push_back(project(law.p.S2,1024*b+j));
                m.push_back(row);
                y.push_back(project(t,b*10+i));
            }
            return resolve(m,y);
        });
    }
    auto y=linear(s,d,2400,2);
    write(path+"original_y",y);
    P target(256);
    for(int k=0;k<256;k++)target[k]=center(Wide(193417)*k*k+549871);
    for(int r:{0,5}){
        int a=r==0?0:1;
        vector<int> cols;
        for(int j:taps(r))cols.push_back(r*512+j);
        extend(s,cols,[&](){
            vector<vector<K>> m;
            for(int b=0;b<30;b++){
                vector<K> v;
                for(int j:cols)v.push_back(project(law.p.S2,1024*b+j%1024));
                m.push_back(v);
            }
            for(int b=0;b<2;b++){
                vector<K> v;
                for(int j:cols)v.push_back(j/240==b?project(law.p.E,j%240):K{});
                m.push_back(v);
            }
            vector<K> v;
            for(int j:cols)v.push_back(project(d,j-2400*a));
            m.push_back(v);
            vector<K> delta(m.size());
            delta.back()=project(target,a);
            subtract(delta.back(),project(y,a));
            return resolve(m,delta);
        });
    }
    auto c=linear(s,d,2400,2);
    assert(c==target);
    assert(linear(s,law.p.E,240,2)==law.D);
    for(int b=0;b<30;b++)assert(linear(s,slice(law.p.S2,b,128*1024),1024,10)==slice(t,b,1280));
    law.p.setup=s;
    law.p.check();
    law.p.second(stoi(argv[1]));
    assert(law.p.S2==read(path+"s2",30*1024*128));
    write(path+"lifted",s);
    cout<<"Materialized a shared setup with all 300 T2 images, preserved S2 and D2 and prescribed B2."<<endl;
}
