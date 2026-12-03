// Collect exact Taylor moments of the logarithm of a finite Euler product.
#include <gmpxx.h>
#include <array>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <utility>

constexpr unsigned degree = 20;
constexpr unsigned max_power = 44;
constexpr uint64_t norm_limit = uint64_t{1} << max_power;
using Pair = std::array<int, 2>;
using Moments = std::array<std::array<mpz_class, degree+1>, 2>;

int main(int argc, char **argv) {
    static_assert(sizeof(unsigned long) == 8);
    if (argc < 3) return 2;
    std::ifstream table(argv[1]);
    std::array<std::array<Pair, max_power+1>, 87> traces{};
    for (auto &row : traces)
        for (unsigned k=1; k<=max_power; ++k)
            if (!(table >> row[k][0] >> row[k][1])) return 2;

    std::map<std::pair<uint64_t, unsigned>, Moments> bins;
    uint64_t count = 0, previous = 0;
    mpz_class power;
    for (int i=2; i<argc; ++i) {
        FILE *input = std::fopen(argv[i], "rb");
        if (!input) return 1;
        unsigned char r[5];
        size_t bytes;
        while ((bytes=std::fread(r,1,5,input)) == 5) {
            const uint64_t p = r[0] + (uint64_t(r[1])<<8) + (uint64_t(r[2])<<16) + (uint64_t(r[3])<<24);
            const unsigned code=r[4];
            if (p <= previous || code >= traces.size()) return 1;
            if ((p==2 || p==7 || p==11) ? code!=(p==2 ? 84u : p==7 ? 85u : 86u)
                                         : code>=84 || (code%42)/7+1!=p%7) return 1;
            ++count;
            previous=p;
            uint64_t n=p;
            for (unsigned k=1; n<=norm_limit; ++k) {
                const Pair &coeff=traces[code][k];
                if (coeff[0] || coeff[1]) {
                    const unsigned shift=std::max(0, 63-__builtin_clzll(n)-7);
                    const uint64_t centre=(n >> shift) << shift, offset=n-centre;
                    Moments &moments=bins[{centre,k}];
                    power=1;
                    for (unsigned j=0; j<=degree; ++j) {
                        for (unsigned v=0; v<2; ++v) {
                            mpz_ptr result=moments[v][j].get_mpz_t();
                            if (coeff[v]>0) mpz_addmul_ui(result,power.get_mpz_t(),coeff[v]);
                            if (coeff[v]<0) mpz_submul_ui(result,power.get_mpz_t(),-coeff[v]);
                        }
                        if (!offset) break;
                        mpz_mul_ui(power.get_mpz_t(),power.get_mpz_t(),offset);
                    }
                }
                if (n>norm_limit/p) break;
                n*=p;
            }
        }
        if (bytes || std::ferror(input)) return 1;
        std::fclose(input);
    }
    std::cout << count << ' ' << previous << '\n';
    for (const auto &[key,moments] : bins) {
        std::cout << key.first << ' ' << key.second;
        for (const auto &row : moments) for (const auto &v : row) std::cout << ' ' << v;
        std::cout << '\n';
    }
    return !std::cout.good();
}
