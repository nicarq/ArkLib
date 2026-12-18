#include "field-check.hpp"

namespace Test {
using namespace Local;

P orbit(const P& tape, int p) {
    P y(2048);
    for (int c=0;c<2560;c+=5)
        for (int j=0;j<2048;++j) y[j]+=tape[2048*c+j];
    P digitsOfImages(11*p*2048);
    for (int i=0;i<p;++i) {
        int weight=p==2 && i==1 ? -1 : i+1;
        P v=y;
        for (auto& x:v) x=center(Wide(x)*weight);
        digits(digitsOfImages,11*i*2048,v,8,11,256);
    }
    return digitsOfImages;
}

Slot entry(const P& data, int r, int j) {
    const int period=data.size()/2048;
    return projectSlot(data,(256*r+j-16768)%period);
}

void modes(const P& data, int p) {
    int minimum=11;
    for (int g=0;g<p;++g) {
        Rows rank(10);
        for (int r=66;r<76;++r) {
            vector<Slot> differences;
            auto first=entry(data,r,g);
            for (int h=1;h<11;++h) {
                auto next=entry(data,r,g+p*h);
                for (int j=0;j<1024;++j) next[j]=minusq(next[j],first[j]);
                differences.push_back(next);
            }
            rank.add(std::move(differences));
        }
        minimum=min(minimum,rank.dim);
    }
    assert(minimum==10);
    Rows unused(2);
    for (int r=66;r<77;++r) unused.add({entry(data,r,224),entry(data,r,224+p)});
    assert(unused.dim==2);
    cout<<"Period "<<p<<" field "<<factor<<" minimum rank modulo constants "<<minimum
        <<" unused sample "<<unused.dim<<endl;
}

void corrections(const P& data) {
    for (int a=0;a<4;++a) {
        auto open=[a](int j) { return j>=16 && j<256 && (j-64*a<14 || j-64*a>=53); };
        vector<int> indices;
        for (int j=16;j+52<256 && indices.size()<24;++j)
            if (open(j) && open(j+22) && open(j+30) && open(j+52)) indices.push_back(j);
        assert(indices.size()>=11);
        Rows rank(indices.size());
        for (int r=66;r<=76;++r) {
            vector<Slot> row;
            for (int j:indices) {
                auto x=entry(data,r,j),y=entry(data,r,j+22);
                auto u=entry(data,r,j+30),v=entry(data,r,j+52);
                for (int k=0;k<1024;++k) x[k]=minusq(minusq(x[k],y[k]),minusq(u[k],v[k]));
                row.push_back(x);
            }
            rank.add(std::move(row));
        }
        assert(rank.dim>=8);
        cout<<"Field "<<factor<<" target "<<a<<" independent after two differences "<<rank.dim<<endl;
    }
}
}

int main() {
    P tape=loadTape("fixture");
    for (Z sign:{ii,q-ii}) {
        Local::factor=sign;
        Local::verifyProduct(tape);
        for (int p:{1,2,4,8,16}) {
            auto data=Test::orbit(tape,p);
            Test::modes(data,p);
            if (p==16) Test::corrections(data);
        }
    }
}
