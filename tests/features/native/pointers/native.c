#include <stdint.h>
#include <stdlib.h>

void *makeCell(int64_t start) {
    int64_t *cell = malloc(sizeof *cell);
    if (cell) *cell = start;
    return cell;
}
void addCell(void *cell, int64_t n) { *(int64_t *)cell += n; }
int64_t readCell(void *cell) { return *(int64_t *)cell; }
void freeCell(void *cell) { free(cell); }
void *noCell(void) { return NULL; }
