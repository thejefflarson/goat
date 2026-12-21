; A program that counts with atomic operations the way an atomic reference
; count does, for `PROGRAM_LL=tests/atomics.ll qemu.sh --release`. On RV32IMC
; each operation is a call to an `__atomic_*` function the board provides. It
; prints, through the host table's `print_int` (field 3, byte offset 12), one
; number per line:
;   3 3 2 1 0   a count retained 3 times, then released to zero (each release
;               prints the count it saw), then loaded
;   10 7        a word's old value after or/and/xor/xchg, then loaded
;   0 1         a compare-and-swap that misses, then one that hits
; and returns 0.

define i32 @goat_main(ptr %host, ptr %ctx, ptr %instance) {
  %count = alloca i32, align 4
  %word = alloca i32, align 4
  %slot = getelementptr inbounds i8, ptr %host, i32 12
  %print = load ptr, ptr %slot, align 4

  store atomic i32 0, ptr %count release, align 4
  %r1 = atomicrmw add ptr %count, i32 1 monotonic
  %r2 = atomicrmw add ptr %count, i32 1 monotonic
  %r3 = atomicrmw add ptr %count, i32 1 monotonic
  %c3 = load atomic i32, ptr %count acquire, align 4
  %c3x = zext i32 %c3 to i64
  call void %print(ptr %ctx, i64 %c3x)
  %s1 = atomicrmw sub ptr %count, i32 1 release
  %s1x = zext i32 %s1 to i64
  call void %print(ptr %ctx, i64 %s1x)
  %s2 = atomicrmw sub ptr %count, i32 1 release
  %s2x = zext i32 %s2 to i64
  call void %print(ptr %ctx, i64 %s2x)
  %s3 = atomicrmw sub ptr %count, i32 1 release
  fence acquire
  %s3x = zext i32 %s3 to i64
  call void %print(ptr %ctx, i64 %s3x)
  %zero = load atomic i32, ptr %count acquire, align 4
  %zerox = zext i32 %zero to i64
  call void %print(ptr %ctx, i64 %zerox)

  store atomic i32 5, ptr %word seq_cst, align 4
  %o0 = atomicrmw or ptr %word, i32 8 seq_cst
  %o1 = atomicrmw and ptr %word, i32 12 seq_cst
  %o2 = atomicrmw xor ptr %word, i32 6 seq_cst
  %o3 = atomicrmw xchg ptr %word, i32 7 seq_cst
  %o3x = zext i32 %o3 to i64
  call void %print(ptr %ctx, i64 %o3x)
  %w = load atomic i32, ptr %word seq_cst, align 4
  %wx = zext i32 %w to i64
  call void %print(ptr %ctx, i64 %wx)

  store atomic i32 9, ptr %word seq_cst, align 4
  %miss = cmpxchg ptr %word, i32 1, i32 2 seq_cst seq_cst
  %missed = extractvalue { i32, i1 } %miss, 1
  %m = zext i1 %missed to i32
  %mx = zext i32 %m to i64
  call void %print(ptr %ctx, i64 %mx)
  %hit = cmpxchg ptr %word, i32 9, i32 4 seq_cst seq_cst
  %hits = extractvalue { i32, i1 } %hit, 1
  %h = zext i1 %hits to i32
  %hx = zext i32 %h to i64
  call void %print(ptr %ctx, i64 %hx)
  ret i32 0
}
