#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <iostream>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr I scale = 10000000000000LL;
constexpr I fixed = I(1)<<54;
constexpr int steps = 32768;
using Cell = std::array<std::int8_t,128>;
using Row = std::array<Cell,2>;
using Tape = std::array<Row,30>;
using Line = std::array<I,128>;

std::vector<I> prices() {
    std::vector<I> values(24*steps+1);
    for (I i=0; i<=24*steps; ++i) {
        Wide d=Wide(i)*(fixed/(steps*16384LL));
        Wide p=fixed-d+(d*d+2*fixed-1)/(2*fixed);
        for (int k=0;k<14;++k) p=(p*p+fixed-1)/fixed;
        values[i]=(1000000000LL*p+fixed-1)/fixed;
    }
    return values;
}

const auto table=prices();

I upper(I cost) {
    if (cost<0) throw std::runtime_error("negative matching cost");
    return table[std::min<I>(24*steps,Wide(cost)*steps/scale)];
}

int weight(int i) {return i%4 ? 2 : 1;}

struct Loss {
    Line first{},matching{},fourth{};
    I sumFirst=0,sumMatching=0;
    void build(const Tape& data,int x,int y,int lag,int sign) {
        Line a{},b{};
        for (const auto& block:data) {
            for (int k=0;k<128;++k) {
                I u=block[x][(-k)&127]*(k==0 ? 1 : -1);
                I v=sign*block[y][(lag-k)&127]*(k<=lag ? 1 : -1);
                I t=(u+v)*(u+v);
                a[k]+=t;
                b[k]+=u*v;
                fourth[k]+=t*t;
            }
        }
        for (int k=0;k<128;++k) {
            first[k]=301150*a[k]-7*fourth[k];
            matching[k]=301150*(a[k]+4*b[k])-56*fourth[k];
            sumFirst+=first[k];
            sumMatching+=matching[k];
        }
    }
    I translated(const Line& f,I sum,int s,int penalty) const {
        auto at=[&](int j){return f[(j-s)&127];};
        return 2455*sum-55*(at(121)+at(122))-405*(at(123)+at(124)+at(125))
            -1555*at(126)-2455*at(127)-900*penalty*fourth[(126-s)&127];
    }
};

void calculate(const Tape& data) {
    I linear=0,matching=0;
    for (int x:{0,1}) for (int y:{0,1}) for (int d=0;d<128;++d)
        for (int sign:{1,-1}) {
            if (x==y && d==0 && sign==-1) continue;
            Loss loss;
            loss.build(data,x,y,d,sign);
            for (int i=0;i<128;++i) {
                int w=weight(i)*weight(i+d);
                linear+=w*upper(loss.translated(loss.first,loss.sumFirst,i,5));
                matching+=w*upper(loss.translated(loss.matching,loss.sumMatching,i,40));
            }
        }
    std::cout<<(linear+1)/2<<" "<<(matching+1)/2<<"\n";
}

int main() {
    Tape pair;
    static_assert(sizeof(pair)==30*2*128);
    while (std::cin.peek()!=EOF) {
        if (!std::cin.read(reinterpret_cast<char*>(&pair),sizeof(pair))) return 2;
        for (const auto& block:pair) for (const auto& cell:block) for (int v:cell)
            if (v < -16 || v > 16) return 3;
        calculate(pair);
    }
    return std::cin.bad();
}
