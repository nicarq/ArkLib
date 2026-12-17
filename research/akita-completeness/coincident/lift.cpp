#include "model/moving/history.hpp"

constexpr int start = 156;
constexpr int inputs = 64*20;
constexpr int equations = 2*511+128;
using Matrix = vector<P>;

int word(int j) {
    return 256*(j/20)+(j%20)*255/19;
}

Matrix equationsOnStrip(const History& p, const P& src) {
    Matrix m(equations,P(inputs+1));
    for (int j=0;j<inputs;j++) {
        int k = word(j);
        for (int row=0;row<2;row++) {
            const auto& entry = p.outer[row].at(0);
            int piece = 8*start-entry.first+k/256;
            assert(piece==16+k/256);
            for (int h=0;h<256;h++)
                m[511*row+k%256+h][j] = mod(entry.second[256*piece+h]);
        }
        int shift = k%128;
        int small = 16*(start-2*64)+k/128;
        for (int h=0;h<128;h++) {
            Z digit = src[128*small+h];
            m[1022+(shift+h)%128][j] = mod(shift+h<128?digit:-digit);
        }
    }
    m[1022][inputs] = 1;
    return m;
}

P solveAndCheck(Matrix m) {
    Matrix original = m;
    int row = 0;
    vector<int> pivots;
    for (int j=0;j<inputs&&row<equations;j++) {
        int i = row;
        while (i<equations&&!m[i][j]) ++i;
        if (i==equations) continue;
        m[row].swap(m[i]);
        Z scale = inv(m[row][j]);
        for (int k=j;k<=inputs;k++) m[row][k] = mult(scale,m[row][k]);
        for (i=row+1;i<equations;i++) {
            Z factor = m[i][j];
            if (!factor) continue;
            for (int k=j;k<=inputs;k++)
                m[i][k] = minusq(m[i][k],mult(factor,m[row][k]));
        }
        pivots.push_back(j);
        row++;
    }
    cout<<"ordinary and image equations, rank "<<row<<" of "<<equations<<endl;
    assert(row==equations);
    P out(inputs);
    while (row) {
        --row;
        Wide value = m[row][inputs];
        for (int k=pivots[row]+1;k<inputs;k++) value -= Wide(m[row][k])*out[k];
        out[pivots[row]] = mod(value);
    }
    for (const auto& line:original) {
        Wide value = -line[inputs];
        for (int j=0;j<inputs;j++) value += Wide(line[j])*out[j];
        assert(mod(value)==0);
    }
    return out;
}

P product(const History& p, int row, const P& setup) {
    const auto& [offset, digits0] = p.outer[row].at(0);
    P out(512);
    for (int j=0;j<88;j++)
        accumulateProduct(out,slice(digits0,j,256),slice(setup,offset+j,256));
    return out;
}

int main() {
    P tape = loadTape("fixture");
    History first(tape);
    for (int j=0;j<2048;j++) {
        assert(first.earlier[j]==tape[j]);
        assert(first.earlier[2048+j]==center(2*tape[j]));
    }
    assert(first.S[0].size()==1&&first.S[0][0].first==0);
    for (int i=1;i<5;i++) assert(first.S[i].empty());
    assert(first.outer[0][0].first==first.outer[1][0].first);
    assert(first.outer[0][0].second!=first.outer[1][0].second);
    P src = slice(first.S2,15,1024*128);
    P shifts = solveAndCheck(equationsOnStrip(first,src));
    P images = linear(first.setup,src,1024,10);
    for (int j=0;j<inputs;j++) {
        int address = 2048*start+word(j);
        tape[address] = center(tape[address]+shifts[j]);
    }
    History second(tape);
    for (int i=0;i<2;i++) assert(product(first,i,first.setup)==product(second,i,second.setup));
    assert(first.earlier==second.earlier&&first.d0==second.d0&&first.f0==second.f0);
    assert(first.S==second.S&&first.e1==second.e1);
    assert(equal(first.T.begin(),first.T.begin()+5*2048,second.T.begin()));
    assert(src==slice(second.S2,15,1024*128));
    images[2*128] = center(images[2*128]+1);
    assert(linear(second.setup,src,1024,10)==images);
    P control = first.setup;
    control[2048*start] = center(control[2048*start]+1);
    for (int i=0;i<2;i++) assert(product(first,i,control)!=product(first,i,first.setup));
    cout<<"uncompensated unit change alters both earlier products"<<endl;
    cout<<"T0, both ordinary B0 products, S1, first five T1 images and source preserved"<<endl;
    cout<<"ten T2 outputs checked, only coefficient zero in row two increments by one"<<endl;
}
