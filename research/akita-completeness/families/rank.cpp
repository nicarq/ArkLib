#include "directions.hpp"
#include "model/moving/correct.hpp"
using namespace Earlier;

using Projections=vector<vector<K>>;
using Columns=vector<vector<P>>;

vector<pair<int,int>> links(){
    vector<pair<int,int>> edges={{151,210},{161,220},{163,222}};
    for(int b=25;b<=28;b++)for(int a:{1,3})edges.emplace_back(10*b+a,10*(b-1)+a-1);
    return edges;
}

Columns sources(const P& s) {
    Columns data(300);
    for(int u=0;u<300;u++)if(u%10<4){
        int b=u/10,a=u%10;
        for(int c=0;c<channels;c++){
            P row(128);
            auto hs=rectangle(c);
            for(int l=0;l<4;l++)if(hs[l]/64==a){
                int j=16*(hs[l]%64)+c%16;
                for(int k=0;k<128;k++)row[k]+=sign(l)*s[128*(b*1024+j)+k];
            }
            data[u].push_back(std::move(row));
        }
    }
    for(auto [u,v]:links()){
        for(int c=0;c<channels;c++)for(int k=0;k<128;k++)
            assert(data[u][c][k]==-data[v][c][k]);
        data[u].clear();
    }
    Columns rows;
    for(auto& col:data)if(!col.empty())rows.push_back(std::move(col));
    assert(rows.size()==109);
    return rows;
}

Columns directions(const Columns& rows,const vector<Words>& lifts){
    Columns m(rows.size(),vector<P>(samples,P(128)));
    for(int i=0;i<int(rows.size());i++){
        vector<int> support;
        for(int c=0;c<channels;c++)if(!zero(rows[i][c]))support.push_back(c);
        for(int j=0;j<samples;j++){
            P total(128+degree);
            for(int c:support)for(int d=0;d<=degree;d++){
                Z a=lifts[j][d*channels+c];
                for(int k=0;k<128;k++)total[k+d]+=a*rows[i][c][k];
            }
            for(int k=0;k<128;k++)m[i][j][k]=mod(total[k]-(k<degree?total[k+128]:0));
        }
    }
    return m;
}

Projections reduce(const Columns& m,Z factor) {
    using namespace Field;
    root=factor;
    int rows=m.size();
    Projections a(rows,vector<K>(samples));
    for(int i=0;i<rows;i++)for(int j=0;j<samples;j++)a[i][j]=project(m[i][j],0);
    for(int c=0;c<rows;c++){
        int r=c;
        while(r<rows&&null(a[r][c]))++r;
        assert(r<rows);
        swap(a[r],a[c]);
        K v=inverse(a[c][c]);
        for(int j=c;j<samples;j++)a[c][j]=times(v,a[c][j]);
        for(int i=0;i<rows;i++)if(i!=c){
            K ratio=a[i][c];
            for(int j=c;j<samples;j++){
                auto x=times(ratio,a[c][j]);
                for(int k=0;k<64;k++)a[i][j][k]=minusq(a[i][j][k],x[k]);
            }
        }
    }
    for(int i=0;i<rows;i++)for(int j=0;j<rows;j++){
        K e{};
        e[0]=i==j;
        assert(a[i][j]==e);
    }
    return a;
}

int complete(const Projections& left,const Projections& right) {
    int n=left.size();
    Kernel::Elimination e(n*degree);
    for(int j=n;j<samples;j++){
        vector<P> tails;
        for(int i=0;i<n;i++)tails.push_back(Kernel::crt(left[i][j],right[i][j]));
        for(int d=0;d<shifts;d++){
            Row v;
            for(auto& t:tails)for(int k=shifts;k<128;k++)v.push_back(mod(t[k-d]));
            e.add(v,-1);
            if(e.rank==n*degree)return e.rank;
        }
    }
    return e.rank;
}

int main(int argc,char**argv){
    assert(argc==2);
    string name=argv[1];
    ifstream f(name+".source",ios::binary);
    P s(30*1024*128);
    for(auto& x:s){
        int a=f.get();
        assert(a>=0);
        x=int8_t(a);
        assert(abs(x)<=16);
    }
    assert(f.peek()==EOF);
    Columns matrix=directions(sources(s),Earlier::read(name+".directions"));
    auto left=reduce(matrix,ii),right=reduce(matrix,q-ii);
    int extra=complete(left,right);
    cout<<name<<"\t"<<matrix.size()<<"\t"<<links().size()<<"\t"<<samples<<"\t"<<shifts
        <<"\t"<<extra<<"\t"<<shifts*matrix.size()+extra<<endl;
    assert(extra==int(matrix.size())*degree);
}
