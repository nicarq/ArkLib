#include "../law/prefix.hpp"

int main() {
    for (Z sign : {ii, -ii}) {
        vector<P> columns;
        for (unsigned j = 0; j < 128; ++j) {
            P unit(128);
            unit[j] = 1;
            const P packed = pack(unit);
            P column(64);
            for (unsigned k = 0; k < 64; ++k)
                column[k] = mod(packed[k] + sign * packed[k + 64]);
            columns.push_back(column);
        }
        for (unsigned j = 0; j < 64; ++j) {
            P scaled = columns[j];
            for (Z &entry : scaled) entry = mod(sign * entry);
            assert(count(columns.begin() + 64, columns.end(), scaled) == 1);
            assert(scaled == columns[j + 64]);
        }
        cout << "Sign " << sign << " has 64 unique raw partners at distance 64\n";
    }
}
