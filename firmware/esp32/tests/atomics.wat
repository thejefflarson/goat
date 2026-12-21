;; A module that declares a shared memory and uses the atomic operations an
;; atomic reference count does, for `PROGRAM_WASM=tests/atomics.wasm qemu.sh`
;; and wamr/tests/shared_memory.rs. WAMR locks an atomic read-modify-write only
;; on a shared memory. It prints, through the board's `goat.print-int`, one
;; number per line:
;;   3 3 2 1 0   a count after three adds, the old value of each of three subs, then loaded
;;   5 13 4 7      a word's old value after or 8, and 6, xor 3, and xchg 7
;;   7 7 9         the old value of a compare-and-swap that misses and of one that hits,
;;                 then the word
;; and `goat_live_allocs` returns 0. Assembled by wamr/tests/shared_memory.rs's
;; `atomics_wasm_is_the_assembled_wat`, which names the command that rewrites it.
(module
  (import "goat" "print-int" (func $print (param i64)))
  (memory (export "memory") 1 1 shared)

  (func $show (param i32)
    (call $print (i64.extend_i32_u (local.get 0))))

  (func (export "goat_entry")
    ;; count lives at address 0
    (i32.atomic.store (i32.const 0) (i32.const 0))
    (drop (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))
    (drop (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))
    (drop (i32.atomic.rmw.add (i32.const 0) (i32.const 1)))
    (call $show (i32.atomic.load (i32.const 0)))
    (call $show (i32.atomic.rmw.sub (i32.const 0) (i32.const 1)))
    (call $show (i32.atomic.rmw.sub (i32.const 0) (i32.const 1)))
    (call $show (i32.atomic.rmw.sub (i32.const 0) (i32.const 1)))
    (atomic.fence)
    (call $show (i32.atomic.load (i32.const 0)))
    ;; word lives at address 4
    (i32.atomic.store (i32.const 4) (i32.const 5))
    (call $show (i32.atomic.rmw.or (i32.const 4) (i32.const 8)))
    (call $show (i32.atomic.rmw.and (i32.const 4) (i32.const 6)))
    (call $show (i32.atomic.rmw.xor (i32.const 4) (i32.const 3)))
    (call $show (i32.atomic.rmw.xchg (i32.const 4) (i32.const 7)))
    (call $show (i32.atomic.rmw.cmpxchg (i32.const 4) (i32.const 0) (i32.const 1)))
    (call $show (i32.atomic.rmw.cmpxchg (i32.const 4) (i32.const 7) (i32.const 9)))
    (call $show (i32.atomic.load (i32.const 4))))

  (func (export "goat_live_allocs") (result i32)
    (i32.const 0)))
