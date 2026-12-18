#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Element = std::uint32_t;
using Vector = std::vector<Element>;
constexpr std::uint64_t p = (std::uint64_t(1)<<32)-99;

Element reciprocal(Element x) {
    std::int64_t a=p,b=x,l=0,r=1;
    while (b) {
        auto quotient=a/b;
        a-=quotient*b;
        l-=quotient*r;
        std::swap(a,b);
        std::swap(l,r);
    }
    assert(a==1);
    Element v=l<0 ? l+std::int64_t(p) : l;
    assert(std::uint64_t(x)*v%p==1);
    return v;
}

int group(int a,int b) {
    assert(a>=0 && b>=0);
    int s=a+b;
    return s*(s+1)/2+b;
}

int rank(std::vector<Vector>& columns) {
    int processed=0;
    for (size_t j=0;j<columns.front().size();++j) {
        int k=processed;
        while (k<int(columns.size()) && !columns[k][j]) ++k;
        if (k==int(columns.size())) continue;
        std::swap(columns[k],columns[processed]);
        auto& lead=columns[processed++];
        std::uint64_t inv=reciprocal(lead[j]);
        for (int i=processed;i<int(columns.size());++i) {
            Vector& v=columns[i];
            if (!v[j]) continue;
            std::uint64_t c=v[j]*inv%p;
            for (size_t h=j;h<v.size();++h) {
                std::uint64_t diff=v[h]+p-c*lead[h]%p;
                v[h]=diff>=p ? diff-p : diff;
            }
            assert(!v[j]);
        }
        if (processed==int(columns.size())) break;
    }
    return processed;
}

int main() {
    int m,n,d;
    while (std::cin>>m>>n>>d) {
        assert(m>0 && n>0 && d>0);
        std::vector<Vector> forms(m,Vector(3*n));
        for (auto& form:forms) for (auto& x:form) {
            if (!(std::cin>>x) || x>=p) return 2;
        }
        std::vector<Vector> columns;
        for (int total=0;total<=d;++total) for (int b=0;b<=total;++b) {
            int a=total-b;
            for (int i=0;i<n;++i) {
                Vector v(m*d*(d+1)/2);
                for (int row=0;row<m;++row) {
                    if (a) v[m*group(a-1,b)+row]=forms[row][i];
                    if (b) v[m*group(a,b-1)+row]=forms[row][n+i];
                    if (total<d) v[m*group(a,b)+row]=forms[row][2*n+i];
                }
                columns.push_back(std::move(v));
            }
        }
        std::cout<<rank(columns)<<" "<<columns.size()<<std::endl;
    }
    return std::cin.eof() ? 0 : 1;
}
