/* Banc d'essai de l'enchère sur le RTL d'Aizelin : le code est le binaire produit par le compilateur prouvé de bedrock2
   (proofs/AuctionSize.v), placé à CODE_BASE ; ce harnais le pilote avec les mêmes enchères pseudo-aléatoires que tools/auction-test.
   Au lieu d'imprimer, il accumule un condensé FNV-1a sur 32 bits des mêmes valeurs (taille, réserve, offres, sortie) et en range un
   point de contrôle toutes les 100 enchères ; tools/auction-rtl/refhash.py calcule les mêmes condensés à partir de la spécification. */
typedef unsigned int uint32_t;
#ifndef NEV
#define NEV 6000
#endif
extern uint32_t callb(uint32_t fn, uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3, uint32_t a4, uint32_t a5, uint32_t a6);
static uint32_t bids[2 * 12], st[3];
uint32_t hist[NEV / 100 + 2];
volatile uint32_t done;
static uint32_t lcg = 12345, h = 2166136261u;
static uint32_t rnd(uint32_t n) { lcg = lcg * 1103515245u + 12345u; return (lcg >> 16) % n; }
static void feed(uint32_t w) { h = (h ^ w) * 16777619u; }
static uint32_t amount(void) {
  switch (rnd(4)) {
    case 0: return rnd(6);
    case 1: return rnd(20);
    case 2: return 0xFFFFFFF0u + rnd(16);
    default: return rnd(1000);
  }
}
int main(void) {
  for (int ev = 0; ev < NEV; ev++) {
    uint32_t n = rnd(13);
    for (uint32_t i = 0; i < n; i++) { bids[2 * i] = 1 + rnd(100000); bids[2 * i + 1] = amount(); }
    uint32_t r = rnd(3) == 0 ? 0 : amount();
    st[0] = st[1] = st[2] = 0xDEADBEEFu;
    callb(CODE_BASE + AUC_CLEAR, (uint32_t)bids, n, r, (uint32_t)st, 0, 0, 0);
    feed(n); feed(r);
    for (uint32_t i = 0; i < 2 * n; i++) feed(bids[i]);
    for (int i = 0; i < 3; i++) feed(st[i]);
    if ((ev + 1) % 100 == 0) hist[(ev + 1) / 100 - 1] = h;
  }
  hist[NEV / 100] = 0xC0FFEE;
  done = 1;
  for (;;) ;
}
