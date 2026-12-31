#include <algorithm>
#include <array>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <limits>
#include <thread>
#include <vector>

namespace {
constexpr int rotations = 64;
using Row = std::array<double, 128>;
int taps[rotations][5][128], slot[128];
double cosine[128], weight[128], result[rotations][rotations];

double joint(int i, int j) {
    double sum = 0;
    for (int k = 0; k <= 64; k++) {
        Row product;
        product.fill(1.);
        for (int h = 0; h < 5; h++) {
            Row poly[32]{}, factor{}, prefix{};
            poly[0].fill(1.);
            for (int t = 0; t < 128; t++) {
                for (int l = 0; l < 128; l++) {
                    int index = k * taps[i][h][t] + l * taps[j][h][t];
                    factor[l] = cosine[(index + 512) % 128];
                }
                if (slot[t])
                    for (int l = 0; l < 128; l++)
                        prefix[l] = prefix[l] * factor[l] + poly[slot[t]][l];
                for (int m = std::min(31, t + 1); m > 0; m--)
                    for (int l = 0; l < 128; l++)
                        poly[m][l] += poly[m - 1][l] * factor[l];
            }
            for (int l = 0; l < 128; l++)
                product[l] *= prefix[l] * 0x1p-98;
        }
        for (int l = 0; l < 128; l++)
            sum += product[l] * weight[k] * weight[l] * (k == 0 || k == 64 ? 1. : 2.);
    }
    return sum;
}
}

int main() {
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
    assert(std::fread(taps, 1, sizeof taps, stdin) == sizeof taps);
    assert(std::fread(slot, 1, sizeof slot, stdin) == sizeof slot);
    assert(std::fread(cosine, 1, sizeof cosine, stdin) == sizeof cosine);
    assert(std::fread(weight, 1, sizeof weight, stdin) == sizeof weight);
    std::vector<std::thread> threads;
    for (int r = 0; r < 8; r++) threads.emplace_back([r] {
        assert(std::fegetround() == FE_TONEAREST);
        std::feclearexcept(FE_ALL_EXCEPT);
        for (int i = r; i < rotations; i += 8)
            for (int j = i; j < rotations; j++)
                result[i][j] = joint(i, j);
        assert(!std::fetestexcept(FE_UNDERFLOW | FE_OVERFLOW | FE_INVALID | FE_DIVBYZERO));
    });
    for (auto& t : threads) t.join();
    assert(std::fwrite(result, 1, sizeof result, stdout) == sizeof result);
}
