void checkLayout(const History& p, const string& name, const P& output) {
    P raw(p.e1.begin()+96*512, p.e1.end());
    assert(raw.size()==28*256);
    for(int r=0;r<5;r++) {
        P sum(4096);
        for(const auto& [h,x]:p.S[r])
            accumulateProduct(sum,x,slice(p.setup,h,2048));
        auto value=reduced(sum);
        assert(value==slice(p.T,r,2048));
        raw.insert(raw.end(),value.begin(),value.begin()+(r==4?1024:2048));
    }
    assert(raw.size()==64*256);
    P logical(64*2048);
    digits(logical,0,raw,16,8,256);
    auto src=pack(logical);
    assert(src==slice(p.S2,15,1024*128));
    int active=0;
    for(int r=0;r<10;r++) {
        P sum(256);
        for(int j=0;j<64;j++) {
            P tape=slice(p.setup,64*r+j,2048);
            P chunk=slice(src,j,2048);
            for(int k=0;k<16;k++)
                accumulateProduct(sum,slice(tape,k,128),slice(chunk,k,128));
        }
        auto value=reduced(sum);
        P code(1024);
        digits(code,0,value,16,8,128);
        assert(pack(code)==slice(output,30+150+r,1024));
    }
    bool sparse=name=="scatterRankOne"||name=="scatterEdge";
    if(sparse) {
        set<int> used=p.input.occupied;
        for(int h=0;h<32;h++)used.insert(h);
        for(int r=0;r<5;r++)for(const auto& [h,x]:p.S[r])used.insert(h);
        for(int a=0;a<10;a++) {
            for(int j=28;j<36;j++)if(!used.count(64*a+j)&&!zero(slice(src,j,2048))) {
                active++;
                break;
            }
        }
        assert(active==10);
    }
    if(name=="constant"||name=="alternating"||name=="field")
        assert(!p.S[1].empty()||!p.S[2].empty()||!p.S[3].empty());
    ofstream check(name+".check");
    check<<sparse<<" "<<active<<"\n";
    assert(check.good());
}
