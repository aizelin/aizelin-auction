/* Banc d'essai de l'enchère : le C engendré par le back-end ToCString de bedrock2 (src/auction.gen.c) tourne en RV32IM sous QEMU système (run.sh), sous qemu-user (run-user.sh, -DUSER_ECALL) ou, sans QEMU, nativement (-DHOST)
   sur 6000 enchères pseudo-aléatoires (0 à 12 offres, égalités fréquentes, montants proches de 2^32, réserve variée) ;
   chaque ligne imprime l'enchère, les 3 mots de sortie de [auc_clear] (drapeau, position, prix). Comparé à ref.py (spécification). */
#include "../../src/auction.gen.c"

#ifdef HOST
#include <stdio.h>
static void putc_(char c) { putchar(c); }
#elif defined(USER_ECALL)
/* qemu-user : écriture par appel système Linux RV32 (write = 64) */
static void putc_(char c) {
  register long a0 __asm__("a0") = 1;
  register const char *a1 __asm__("a1") = &c;
  register long a2 __asm__("a2") = 1;
  register long a7 __asm__("a7") = 64;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
}
#else
#define UART (*(volatile uint8_t *)0x10000000)
static void putc_(char c) { UART = (uint8_t)c; }
#endif
static void puts_(const char *s) { while (*s) putc_(*s++); }
static void print_dec(uint32_t v) {
  char b[12]; int i = 0;
  if (v == 0) { putc_('0'); return; }
  while (v) { b[i++] = '0' + (v % 10); v /= 10; }
  while (i) putc_(b[--i]);
}

static uint32_t bids[2 * 12], st[3];
static uint32_t lcg = 12345;
static uint32_t rnd(uint32_t n) { lcg = lcg * 1103515245u + 12345u; return (lcg >> 16) % n; }
static uint32_t amount(void) {
  switch (rnd(4)) {
    case 0: return rnd(6);
    case 1: return rnd(20);
    case 2: return 0xFFFFFFF0u + rnd(16);
    default: return rnd(1000);
  }
}

int main(void) {
  for (int ev = 0; ev < 6000; ev++) {
    uint32_t n = rnd(13);
    for (uint32_t i = 0; i < n; i++) { bids[2 * i] = 1 + rnd(100000); bids[2 * i + 1] = amount(); }
    uint32_t r = rnd(3) == 0 ? 0 : amount();
    st[0] = st[1] = st[2] = 0xDEADBEEFu;
    auc_clear((br_word_t)bids, n, r, (br_word_t)st);
    print_dec(n); puts_(" r="); print_dec(r); puts_(" |");
    for (uint32_t i = 0; i < n; i++) { putc_(' '); print_dec(bids[2 * i]); putc_(':'); print_dec(bids[2 * i + 1]); }
    puts_(" |");
    for (int i = 0; i < 3; i++) { putc_(' '); print_dec(st[i]); }
    putc_('\n');
  }
  return 0;
}

#ifndef HOST
void *memcpy(void *d, const void *s, unsigned long n) {
  uint8_t *dd = d; const uint8_t *ss = s;
  while (n--) *dd++ = *ss++;
  return d;
}
#endif
