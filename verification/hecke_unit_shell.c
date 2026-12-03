/* Enumerate an integer relaxation of a positive quadratic form equal to a sum of squares. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 48, ROWS = 4, PRIME = 65731 };
static int64_t slope[N][N], diagonal[N], limit[N], error[N], evaluations[ROWS][N];
static int64_t x[N], scale;
static uint64_t leaves;
static int emit_all;
static int read_integer(int64_t *value) { return scanf("%" SCNd64, value) == 1; }

static void visit(const int64_t residues[ROWS], int nonzero) {
    leaves += nonzero ? 2 : 1;
    if (!emit_all) {
        for (int r = 0; r < ROWS; r += 2) {
            if (((residues[r] % PRIME) * (residues[r+1] % PRIME) - 1) % PRIME != 0)
                return;
        }
    }
    for (int sign = 1; sign >= (nonzero ? -1 : 1); sign -= 2) {
        for (int j = 0; j < N; ++j)
            printf("%" PRId64 "%c", sign*x[j], j == N-1 ? '\n' : ' ');
    }
}

static void enumerate(int i, int64_t remaining, const int64_t centers[N],
                      const int64_t residues[ROWS], int nonzero) {
    int64_t next[N], values[ROWS];
    for (int64_t k = nonzero ? -limit[i] : 0; k <= limit[i]; ++k) {
        int64_t distance = llabs(scale*k + centers[i]) - error[i];
        if (distance < 0) distance = 0;
        __int128 cost = (__int128)diagonal[i] * distance * distance;
        if (cost > remaining) continue;
        x[i] = k;
        if (k == 0) {
            if (i == 0) visit(residues, nonzero);
            else enumerate(i-1, remaining-(int64_t)cost, centers, residues, nonzero);
        } else {
            for (int r = 0; r < ROWS; ++r) values[r] = residues[r] + k*evaluations[r][i];
            if (i == 0) visit(values, 1);
            else {
                for (int j = 0; j < i; ++j) next[j] = centers[j]+k*slope[i][j];
                enumerate(i-1, remaining-(int64_t)cost, next, values, 1);
            }
        }
    }
}

int main(int argc, char **argv) {
    emit_all = argc == 2 && argv[1][0] == 'a';
    int64_t budget;
    if (!read_integer(&scale) || !read_integer(&budget)) return 1;
    for (int i = 0; i < N; ++i) {
        if (!read_integer(&limit[i]) || !read_integer(&diagonal[i]) ||
            !read_integer(&error[i])) return 1;
        for (int j = i+1; j < N; ++j) if (!read_integer(&slope[j][i])) return 1;
    }
    for (int i = 0; i < ROWS; ++i)
        for (int j = 0; j < N; ++j)
            if (!read_integer(&evaluations[i][j])) return 1;
    int64_t centers[N] = {0}, residues[ROWS] = {0};
    enumerate(N-1, budget, centers, residues, 0);
    printf("leaves %" PRIu64 "\n", leaves);
    return 0;
}
