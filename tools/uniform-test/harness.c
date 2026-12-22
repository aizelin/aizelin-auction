/* Banc d'essai du prix uniforme : le C engendré par le back-end ToCString de bedrock2 (src/uniform.gen.c) tourne en RV32IM
   sous qemu-user (run-user.sh) ou, sans QEMU, nativement (-DHOST), sur 6000 enchères pseudo-aléatoires (0 à 12 offres,
   0 à 13 unités, égalités fréquentes, montants proches de 2^32, réserve variée) ; chaque ligne imprime l'enchère, le prix
   et les 12 mots de sortie (les mots au-delà du nombre d'offres doivent rester intacts).  Comparé à ref.py. */
#include "../../src/uniform.gen.c"

#ifdef HOST
#include <stdio.h>
static void putc_(char c) { putchar(c); }
#else
/* qemu-user : écriture par appel système Linux RV32 (write = 64) */
static void putc_(char c) {
  register long a0 __asm__("a0") = 1;
  register const char *a1 __asm__("a1") = &c;
  register long a2 __asm__("a2") = 1;
  register long a7 __asm__("a7") = 64;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
}
#endif
static void puts_(const char *s) { while (*s) putc_(*s++); }
static void print_dec(uint32_t v) {
  char b[12]; int i = 0;
  if (v == 0) { putc_('0'); return; }
  while (v) { b[i++] = '0' + (v % 10); v /= 10; }
  while (i) putc_(b[--i]);
}

static uint32_t bids[2 * 12], st[2], out[12];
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
    uint32_t k = rnd(14);
    uint32_t r = rnd(3) == 0 ? 0 : amount();
    st[0] = st[1] = 0xDEADBEEFu;
    for (int i = 0; i < 12; i++) out[i] = 0xDEADBEEFu;
    uni_clear((br_word_t)bids, n, k, r, (br_word_t)st, (br_word_t)out);
    print_dec(n); puts_(" k="); print_dec(k); puts_(" r="); print_dec(r); puts_(" |");
    for (uint32_t i = 0; i < n; i++) { putc_(' '); print_dec(bids[2 * i]); putc_(':'); print_dec(bids[2 * i + 1]); }
    puts_(" | "); print_dec(st[1]); puts_(" |");
    for (int i = 0; i < 12; i++) { putc_(' '); print_dec(out[i]); }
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
