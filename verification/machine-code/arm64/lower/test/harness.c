/* Runs the cases of a file made by Cases.lean on an ARM64 (or qemu-aarch64) and compares results.
   Test code only. No libc. All numbers in the file are little-endian 64-bit words, all byte strings
   are padded to 8 bytes:
     code size, code, argument count, arguments (0, word | 1, size, bytes),
     result (0, word | 1, size, bytes).
   Each array ends at an unmapped page, so an access past its end is a fault. */
typedef unsigned long u64;
typedef unsigned char u8;

static long sys(long n, long a, long b, long c, long d, long e, long f) {
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c,
                x3 __asm__("x3") = d, x4 __asm__("x4") = e, x5 __asm__("x5") = f;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory");
  return x0;
}
static void put(const char *s) { u64 n = 0; while (s[n]) n++; sys(64, 1, (long)s, n, 0, 0, 0); }
static void num(u64 v) {
  char b[24]; int i = 23; b[i] = 0;
  do b[--i] = '0' + v % 10; while (v /= 10);
  put(b + i);
}
static void quit(int c) { sys(93, c, 0, 0, 0, 0, 0); __builtin_unreachable(); }

#define PAGE 65536ul
static u8 *map(u64 n) {
  long p = sys(222, 0, n, 3, 0x22, -1, 0);
  if (p < 0 && p > -4096) { put("mmap failed\n"); quit(2); }
  return (u8 *)p;
}
struct buf { u8 *base, *p; u64 room, n; };
/* n bytes at the end of a page, 32 bytes before them set to 0xa5, then an unmapped page */
static struct buf fresh(u64 n) {
  struct buf b;
  b.room = (n + 32 + PAGE - 1) / PAGE * PAGE; b.n = n;
  b.base = map(b.room + PAGE);
  sys(226, (long)(b.base + b.room), PAGE, 0, 0, 0, 0);
  b.p = b.base + b.room - n;
  for (u64 i = 1; i <= 32; i++) b.p[-(long)i] = 0xa5;
  return b;
}
static void release(struct buf b) { sys(215, (long)b.base, b.room + PAGE, 0, 0, 0, 0); }

/* Set x18..x29 and d8..d15 to a pattern, call, and look at them and at sp after the return.
   Returns 0 if they are unchanged; the result of the call goes to a[8]. */
u64 trampoline(void *f, u64 *a);
__asm__(
"trampoline:\n"
"  stp x29, x30, [sp, #-176]!\n  stp x19, x20, [sp, #16]\n  stp x21, x22, [sp, #32]\n"
"  stp x23, x24, [sp, #48]\n  stp x25, x26, [sp, #64]\n  stp x27, x28, [sp, #80]\n"
"  stp d8, d9, [sp, #96]\n  stp d10, d11, [sp, #112]\n  stp d12, d13, [sp, #128]\n"
"  stp d14, d15, [sp, #144]\n  str x1, [sp, #160]\n"
"  adrp x9, savedsp\n  add x9, x9, :lo12:savedsp\n  mov x10, sp\n  str x10, [x9]\n"
"  mov x16, x0\n  mov x17, x1\n"
"  .irp r,18,19,20,21,22,23,24,25,26,27,28,29\n  mov x\\r, #(1000+\\r)\n  .endr\n"
"  .irp r,8,9,10,11,12,13,14,15\n  mov x9, #(2000+\\r)\n  fmov d\\r, x9\n  .endr\n"
"  ldp x0, x1, [x17]\n  ldp x2, x3, [x17, #16]\n  ldp x4, x5, [x17, #32]\n  ldp x6, x7, [x17, #48]\n"
"  blr x16\n"
"  mov x11, #0\n"
"  .irp r,18,19,20,21,22,23,24,25,26,27,28,29\n  sub x9, x\\r, #(1000+\\r)\n  orr x11, x11, x9\n  .endr\n"
"  .irp r,8,9,10,11,12,13,14,15\n  fmov x9, d\\r\n  sub x9, x9, #(2000+\\r)\n  orr x11, x11, x9\n  .endr\n"
"  adrp x9, savedsp\n  add x9, x9, :lo12:savedsp\n  ldr x10, [x9]\n  mov x12, sp\n  sub x12, x12, x10\n"
"  orr x11, x11, x12\n  mov sp, x10\n"
"  ldr x1, [sp, #160]\n  str x0, [x1, #64]\n  mov x0, x11\n"
"  ldp x19, x20, [sp, #16]\n  ldp x21, x22, [sp, #32]\n  ldp x23, x24, [sp, #48]\n"
"  ldp x25, x26, [sp, #64]\n  ldp x27, x28, [sp, #80]\n  ldp d8, d9, [sp, #96]\n"
"  ldp d10, d11, [sp, #112]\n  ldp d12, d13, [sp, #128]\n  ldp d14, d15, [sp, #144]\n"
"  ldp x29, x30, [sp], #176\n  ret\n");
u64 savedsp;

static const u8 *in, *end;
static u64 word(void) { u64 v; __builtin_memcpy(&v, in, 8); in += 8; return v; }
static const u8 *bytes(u64 n) { const u8 *p = in; in += (n + 7) & ~7ul; return p; }
static int same(const u8 *a, const u8 *b, u64 n) { for (u64 i = 0; i < n; i++) if (a[i] != b[i]) return 0; return 1; }
static int guarded(struct buf b) { for (u64 i = 1; i <= 32; i++) if (b.p[-(long)i] != 0xa5) return 0; return 1; }

void *memcpy(void *d, const void *s, u64 n) { for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = ((const u8 *)s)[i]; return d; }

void run(u64 *stack) {
  if (stack[0] < 2) { put("usage: harness file\n"); quit(2); }
  long fd = sys(56, -100, stack[2], 0, 0, 0, 0);
  if (fd < 0) { put("cannot open the file\n"); quit(2); }
  u64 size = sys(62, fd, 0, 2, 0, 0, 0);
  in = (u8 *)sys(222, 0, size, 1, 2, fd, 0); end = in + size;
  u64 count = 0, bad = 0;
  while (in < end) {
    u64 a[9] = {0}; struct buf bufs[9]; const u8 *orig[9]; int nb = 0, na = 0;
    u64 cs = word(); const u8 *code = bytes(cs);
    u8 *text = map(PAGE * ((cs + PAGE - 1) / PAGE));
    memcpy(text, code, cs);
    sys(226, (long)text, cs, 5, 0, 0, 0);
    for (u64 i = 0; i < cs; i += 4) __asm__ volatile("dc cvau, %0\n dsb ish\n ic ivau, %0" : : "r"(text + i));
    __asm__ volatile("dsb ish\n isb");
    for (u64 n = word(); n; n--) {
      if (word() == 0) a[na++] = word();
      else {
        u64 sz = word(); const u8 *p = bytes(sz);
        bufs[nb] = fresh(sz); orig[nb] = p; memcpy(bufs[nb].p, p, sz);
        a[na++] = (u64)bufs[nb].p; a[na++] = sz; nb++;
      }
    }
    u64 kind = word(), want = word(); const u8 *wb = 0; struct buf out;
    if (kind) { wb = bytes(want); out = fresh(want); for (u64 i = 0; i < want; i++) out.p[i] = 0xcc;
      a[na++] = (u64)out.p; a[na++] = want; }
    const char *why = 0;
    if (na > 8) why = "too many arguments";
    else {
      if (trampoline(text, a)) why = "a saved register changed";
      if (kind ? a[8] != (u64)out.p || !same(out.p, wb, want) : a[8] != want) why = "wrong result";
      if (kind && !guarded(out)) why = "write before the buffer";
      for (int i = 0; i < nb; i++) if (!same(bufs[i].p, orig[i], bufs[i].n) || !guarded(bufs[i])) why = "an input changed";
    }
    if (why) { bad++; put("case "); num(count); put(": "); put(why); put("\n"); }
    for (int i = 0; i < nb; i++) release(bufs[i]);
    if (kind) release(out);
    sys(215, (long)text, PAGE * ((cs + PAGE - 1) / PAGE), 0, 0, 0, 0);
    count++;
  }
  num(count); put(" cases, "); num(bad); put(" failures\n");
  quit(bad != 0);
}
__asm__(".globl _start\n_start:\n  mov x0, sp\n  bl run\n");
