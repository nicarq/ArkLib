#include "profiles.hpp"
#include "record.hpp"

void period(const History& p, const string& name) {
    vector<P> cells(30, P(2048));
    for (const auto& [j, x] : p.S[0])
        if (j < 30) cells[j] = x;
    ofstream output(name + ".period", ios::binary);
    for (const auto& x : cells)
        for (Z digit : x) {
            assert(-4 <= digit && digit <= 3);
            output.put(char(int8_t(digit)));
        }
    assert(output.good());
}

int main() {
    auto tape = loadTape("fixture");
    History initial(tape);
    for (int k : {1, 2, 8}) {
        History p = initial;
        repeatBlocks(p, tape, k);
        string name = k == 1 ? "constant" : k == 2 ? "alternating" : "field";
        saveSource(p, name);
        writeWitness(p, name);
        period(p, name);
    }
}
