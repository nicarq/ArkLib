P pairedChange(const P& src, const P& opening, int address) {
    P diff(2048);
    for (int j=0; j<2048; j++)
        diff[j] = opening[2048*address+j]-opening[2048*(address+704)+j];
    for (int i=0; i<8; i++) for (int j=i+1; j<8; j++) {
        P delta(2048);
        for (int h=0; h<256; h++) {
            delta[i*256+h] = diff[j*256+h];
            delta[j*256+h] = -diff[i*256+h];
        }
        P raw(512);
        for (int h : {i,j}) accumulateProduct(raw,slice(delta,h,256),slice(diff,h,256));
        assert(zero(raw));
        if (!zero(linear(delta,slice(src,address%64,2048),16,1))) return delta;
    }
    assert(false);
    return {};
}

void pairedHistory(const History& p, P& tape, const P& src, const P& images) {
    P opening(p.e0.size()*11);
    digits(opening,0,p.e0,8,11,256);
    for (int a=0; a<10; a++) {
        int j = max(32,64*a+28);
        P delta = pairedChange(src,opening,j);
        for (int row=0; row<8; row++) {
            int i = j/11;
            auto& first = p.outer[row][i];
            auto& other = p.outer[row][i+64];
            assert(first.second == other.second && other.first-first.first == 704*8);
            P both(512);
            for (int h=0; h<8; h++) {
                auto u = slice(delta,h,256);
                int t = 8*j+h-first.first;
                accumulateProduct(both,u,slice(first.second,t,256));
                accumulateProduct(both,u,slice(other.second,t,256),-1);
            }
            assert(zero(both));
        }
        for (int h=0; h<2048; h++) {
            int x = 2048*j+h;
            int y = x+2048*704;
            tape[x] = center(tape[x]+delta[h]);
            tape[y] = center(tape[y]-delta[h]);
        }
    }
    History moved(tape);
    assert(moved.earlier == p.earlier && moved.d0 == p.d0 && moved.f0 == p.f0);
    assert(moved.S == p.S && moved.e1 == p.e1);
    assert(equal(p.T.begin(),p.T.begin()+5*2048,moved.T.begin()));
    assert(src == slice(moved.S2,15,1024*128));
    auto updated = linear(moved.setup,src,1024,10);
    for (int a=0; a<10; a++) assert(slice(updated,a,128) != slice(images,a,128));
    cout << "ten paired changes preserve all ordinary B0 products and D0" << endl;
    cout << "T0, S1, early T1, E1 and source fixed, all ten output rows change" << endl;
}
