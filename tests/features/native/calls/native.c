#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

bool isEven(int64_t n) { return n % 2 == 0; }
const char *yesNo(bool yes) { return yes ? "yes" : "no"; }
int64_t lengthOf(const char *text) { return (int64_t)strlen(text); }
void forgetAll(void) {}

// one buffer for every answer: Trellis copies what it is given
const char *findName(int64_t n) {
    static char buffer[32];
    if (n > 14) return NULL;
    snprintf(buffer, sizeof buffer, "number %lld", (long long)n);
    return buffer;
}
