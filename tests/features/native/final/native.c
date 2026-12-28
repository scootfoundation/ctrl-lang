#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

void leave(int64_t status) {
    fflush(stdout);
    exit((int)status);
}
