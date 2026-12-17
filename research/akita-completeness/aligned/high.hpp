#pragma once
#include "../moving/system.hpp"

namespace Aligned {
using Direction=vector<P>;

struct Projection {
    const History& p;
    const vector<int>& active;
    int bucket,row;
    vector<int> columns;
    Basis plus,minus;
    set<int> taken;
    explicit Projection(const History& history,const vector<int>& live,int r):p(history),active(live),row(r){
        assert(p.input.blocks.size()==6&&(row==5||row==6));
        bucket=p.input.blocks[0]/128;
        for(int b=0;b<6;b++)assert(count(p.input.blocks.begin(),p.input.blocks.end(),128*bucket+32+b)==1);
        for(int j=0;j<1024;j++)if(!p.input.strict.count(64*row+j/16))columns.push_back(j);
    }
    int width()const{return int(columns.size());}
    int dimension()const{return width()+int(active.size());}
    int pivots(Z component,Basis& m){
        root=component;
        for(unsigned i=0;i<active.size();i++){
            vector<K> row;
            for(int col:columns)row.push_back(project(p.S2,active[i]*1024+col));
            row.resize(dimension());
            row[width()+i][0]=q-1;
            assert(m.insert(std::move(row)));
        }
        int rank=0;
        for(int j:m.pivots)if(j<width()){taken.insert(j);rank++;}
        return rank;
    }
    Direction lift(int j)const{
        auto u=Kernel::single(plus,dimension(),j,ii);
        auto v=Kernel::single(minus,dimension(),j,q-ii);
        Direction out;
        for(int i=0;i<width();i++)out.push_back(Kernel::crt(u[i],v[i]));
        return out;
    }
    void write(ostream& f,const string& kind,int label,const Direction& x)const{
        f<<kind<<" "<<label<<" "<<count_if(x.begin(),x.end(),[](const P& a){return !zero(a);})<<"\n";
        for(int i=0;i<width();i++)if(!zero(x[i])){
            f<<columns[i];
            for(auto c:x[i])f<<" "<<c;
            f<<"\n";
        }
        assert(f);
    }
    bool certify(ostream& log,ostream* proof=nullptr){
        int r=pivots(ii,plus),s=pivots(q-ii,minus);
        log<<"A2 "<<row<<" bucket "<<bucket<<" columns "<<width()<<" images "<<active.size()
           <<" plus "<<r<<" minus "<<s<<" pivots "<<taken.size()<<endl;
        if(r!=int(active.size())||s!=int(active.size()))return false;
        Kernel::Map earlier(p,2*row,8+bucket,columns);
        earlier.remaining({});
        if(earlier.needed.size()!=511)return false;
        Kernel::Elimination linear(511);
        vector<Direction> nulls;
        for(int l=0;l<width()&&linear.rank<511;l++)if(!taken.count(l)&&p.input.occupied.count(64*row+columns[l]/16)){
            auto v=lift(l);
            Rows contributions(128,Row(511));
            earlier.appendImages(v,contributions,0);
            int before=linear.rank;
            for(int i=0;i<128;i++)linear.add(contributions[i],proof?128*int(nulls.size())+i:-1);
            if(linear.rank!=before){
                log<<"null "<<columns[l]<<" added "<<linear.rank-before<<" rank "<<linear.rank<<endl;
                if(proof){
                    write(*proof,"kernel",columns[l],v);
                    nulls.push_back(std::move(v));
                }
            }
        }
        if(linear.rank!=511)return false;
        log<<"joint "<<128*active.size()+511<<" setup_words "<<128*width()<<endl;
        if(!proof)return true;
        for(unsigned i=0;i<active.size();i++){
            auto z=lift(width()+i);
            write(*proof,"right",active[i],z);
            if(i)continue;
            Rows y(128,Row(511));
            earlier.appendImages(z,y,0);
            for(auto& w:y[0])w=minusq(0,w);
            P coeff=linear.solve(y[0],128*int(nulls.size()));
            for(unsigned j=0;j<nulls.size();j++)for(int h=0;h<width();h++)if(!zero(nulls[j][h])){
                auto part=convolution(slice(coeff,j,128),nulls[j][h]);
                for(int k=0;k<128;k++)z[h][k]=center(z[h][k]+part[k]);
            }
            write(*proof,"corrected",active[0],z);
        }
        return true;
    }
};

}
