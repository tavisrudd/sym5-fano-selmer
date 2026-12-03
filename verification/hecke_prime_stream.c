/* Emit (little-endian prime, Frobenius class) for an inclusive interval. */
#include <pari/pari.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    ulong low = strtoul(argv[1], NULL, 10), high = strtoul(argv[2], NULL, 10);
    if (low < 2 || low > high || high > UINT32_MAX) return 2;
    pari_init(16000000, 60000);
    GEN curve = gp_read_str("ellinit([0,-1,0,-77,289])");
    GEN poly = gp_read_str("x^8-2*x^7-14*x^6+70*x^5-63*x^4-154*x^3+56*x^2+496*x-313");
    GEN x = RgX_to_Flx(pol_x(0), 7);
    forprime_t primes;
    u_forprime_init(&primes, low, high);
    pari_sp mark = avma;
    ulong p;
    while ((p = u_forprime_next(&primes))) {
        unsigned code;
        if (p == 2 || p == 7 || p == 11) {
            code = p == 2 ? 84 : p == 7 ? 85 : 86;
        } else {
            unsigned trace = umodiu(ellap(curve, utoipos(p)), 7);
            unsigned det = p % 7;
            code = trace + 7*(det-1);
            /* At 41 the octic maximal order has five primes above 41. */
            if ((trace*trace+28-4*det) % 7 == 0 && p != 41) {
                GEN reduced = RgX_to_Flx(poly, p);
                if (Flx_equal(Flxq_powu(x, p, reduced, p), x)) code += 42;
            }
        }
        unsigned char record[5] = {p, p >> 8, p >> 16, p >> 24, code};
        if (fwrite(record, 1, sizeof(record), stdout) != sizeof(record)) return 1;
        set_avma(mark);
    }
    pari_close();
    return fflush(stdout) != 0;
}
