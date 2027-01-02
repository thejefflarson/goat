; Two threads each hold one reference to a cell {count, payload}. Each reads the payload and drops
; its reference as goat's generated code does, and the last one writes the payload. As written the
; program is race-free; with a `monotonic` decrement in place of the `release` one it is a data race
; ThreadSanitizer must report. .github/scripts/tsan-test.sh builds both through tsan-clang.sh to
; prove the tsan job can pass and can fail on generated code.
@cell = global [2 x i32] [i32 2, i32 7]

declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)

define internal ptr @holder(ptr %arg) {
entry:
  %payload.at = getelementptr inbounds [2 x i32], ptr @cell, i32 0, i32 1
  %payload = load i32, ptr %payload.at
  %count = atomicrmw sub ptr @cell, i32 1 release
  %last = icmp eq i32 %count, 1
  br i1 %last, label %drop, label %done
drop:
  fence acquire
  store i32 0, ptr %payload.at
  br label %done
done:
  %result = inttoptr i32 %payload to ptr
  ret ptr %result
}

define i32 @main() {
entry:
  %a.at = alloca i64
  %b.at = alloca i64
  %made.a = call i32 @pthread_create(ptr %a.at, ptr null, ptr @holder, ptr null)
  %made.b = call i32 @pthread_create(ptr %b.at, ptr null, ptr @holder, ptr null)
  %a = load i64, ptr %a.at
  %b = load i64, ptr %b.at
  %joined.a = call i32 @pthread_join(i64 %a, ptr null)
  %joined.b = call i32 @pthread_join(i64 %b, ptr null)
  ret i32 0
}
