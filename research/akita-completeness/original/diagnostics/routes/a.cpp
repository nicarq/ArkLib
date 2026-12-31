#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cfenv>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <thread>
#include <vector>

#pragma STDC FENV_ACCESS ON

namespace {
struct Complex {
    double r, i;
    Complex operator+(Complex b) const { return {r+b.r,i+b.i}; }
    Complex operator*(Complex b) const { return {r*b.r-i*b.i,r*b.i+i*b.r}; }
    Complex operator*(double b) const { return {r*b,i*b}; }
    double norm() const { return std::abs(r)+std::abs(i); }
};

constexpr int last = 320;
constexpr int kept = 9;
using Cell = std::array<int8_t,128>;
using Terms = std::array<Complex,9>;
using Column = std::array<int,12>;
int bound[31];
Complex prices[last+1];
Complex factors[last+1][33][5];
std::vector<Cell> cells;
std::vector<Column> columns;

Complex mask(const Cell& x, int site, int freq, int start, int end) {
    Complex elementary[32]{};
    elementary[0]={1,0};
    Complex prefix{};
    int cursor=0;
    for (int j=0; j<=bound[30]; ++j) {
        int v=j<=site ? x[site-j] : -x[128+site-j];
        Complex a=factors[freq][16+v][j<64?start:end];
        if (j==bound[cursor]) {
            ++cursor;
            prefix=prefix*a+elementary[cursor];
        }
        for(int t=std::min(31,j+1); t>=1; --t)
            elementary[t]=elementary[t]+elementary[t-1]*a;
    }
    return prefix*0x1p-98;
}

Terms transform(const Cell& x, int site, int freq, int shift) {
    Terms values{};
    if (!shift) {
        values[4]=mask(x,site,freq,2,2);
        return values;
    }
    for (int a=-1;a<=1;++a)
        for (int b=-1;b<=1;++b)
            values[4+3*a+b]=mask(x,site,freq,2+a*shift,2+b*shift);
    return values;
}

Complex weighted(const Terms& a,const Terms& b) {
    Complex z{};
    for(int k=0;k<9;++k)
        z=z+(a[k]*b[k])*((k%3==1?0.5:0.25)*(k/3==1?0.5:0.25));
    return z;
}

Complex shared(const Terms& signs) {
    Terms square{};
    for (int k=0;k<9;++k) square[k]=signs[k]*signs[k];
    return weighted(square,square);
}

struct Sum {
    double main=0;
    double tail=0;
    double maximum=0;
};

Sum rotation(int site) {
    Sum sum;
    std::vector<double> envelope(columns.size(),1);
    std::vector<Terms> values(cells.size());
    std::vector<int> shift(cells.size());
    for (auto& c:columns) {
        for (int b=0;b<6;++b) shift[c[b]]=2;
    }
    int fixed=columns.front()[7];
    double remainder=0;
    for (int k=0;k<=last;++k) {
        Complex offset=shared(transform(cells[fixed],site,k,1));
        if (k>kept) {
            remainder+=prices[k].norm()*(offset.norm()+1e-8);
            continue;
        }
        for (int j=0;j<int(cells.size());++j)
            values[j]=transform(cells[j],site,k,shift[j]);
        int j=0;
        for (auto& c:columns) {
            Complex z=offset*values[c[6]][4]*values[c[11]][4];
            for (int i=0;i<3;++i)
                z=z*weighted(values[c[i]],values[c[i+3]]);
            sum.main+=(z*prices[k]).r;
            if (!k) {
                for (int i:{0,1,2,3,4,5,6,11})
                    envelope[j]*=values[c[i]][4].r;
                sum.maximum=std::max(sum.maximum,envelope[j]);
            }
            ++j;
        }
    }
    for (double e:envelope) sum.tail+=remainder*e;
    return sum;
}

template<class T> void read(T& x) { assert(std::fread(&x,sizeof x,1,stdin)==1); }
}

int main() {
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
    assert(std::fegetround()==FE_TONEAREST);
    std::feclearexcept(FE_ALL_EXCEPT);
    read(bound);
    read(prices);
    read(factors);
    int count;
    read(count);
    cells.resize(count);
    for(auto& c:cells) read(c);
    read(count);
    columns.resize(count);
    for(auto& c:columns) read(c);
    Terms v=transform(Cell{},0,0,2);
    double pair=weighted(v,v).r;
    double base=shared(transform(Cell{},0,0,1)).r;
    constexpr int jobs=8;
    std::array<std::thread,jobs> threads;
    std::array<Sum,128> values{};
    for (int i=0;i<jobs;++i) threads[i]=std::thread([&,i]{
        std::feclearexcept(FE_ALL_EXCEPT);
        for(int j=i;j<128;j+=jobs) values[j]=rotation(j);
        assert(!std::fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
    });
    for(auto& t:threads) t.join();
    Sum result;
    for(auto& v:values) {
        result.main+=v.main;
        result.tail+=v.tail;
        result.maximum=std::max(result.maximum,v.maximum);
    }
    assert(!std::fetestexcept(FE_UNDERFLOW|FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));
    std::printf("%.14g %.14g %.14g %.14g\n",pair*pair*pair*base,
                result.main,result.tail,result.maximum);
}
