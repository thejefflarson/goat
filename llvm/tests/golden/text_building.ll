; goat native backend: textual LLVM IR

%goat_host = type { i32, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr }
%goat_instance = type { i32, i32, i32, i32, i32, ptr, i64, ptr, ptr, [8 x i64], i64, i64, [55 x ptr], ptr, ptr, ptr, ptr, i32, i32, ptr, ptr, i32 }
%goat_value = type { i32, i64, i64 }

declare i32 @llvm.ctlz.i32(i32, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare { i64, i1 } @llvm.sadd.with.overflow.i64(i64, i64)

@goat.text.0 = private unnamed_addr constant [23 x i8] c"this number got too big"
@goat.text.1 = private unnamed_addr constant [29 x i8] c"the program ran out of memory"
@goat.text.2 = private unnamed_addr constant [33 x i8] c"a freed heap block was written to"
@goat.text.3 = private unnamed_addr constant [31 x i8] c"a heap block was released twice"
@goat.text.4 = private unnamed_addr constant [37 x i8] c"a slice can't take fewer than 0 bytes"
@goat.text.5 = private unnamed_addr constant [33 x i8] c"this slice starts before the text"
@goat.text.6 = private unnamed_addr constant [40 x i8] c"this slice goes past the end of the text"
@goat.text.7 = private unnamed_addr constant [35 x i8] c"this slice cuts a character in half"


@goat.static.0 = private unnamed_addr constant { i32, i32, i32, [6 x i8] } { i32 -1, i32 0, i32 6, [6 x i8] c"h\C3\A9llo" }
@goat.static.1 = private unnamed_addr constant { i32, i32, i32, [7 x i8] } { i32 -1, i32 0, i32 7, [7 x i8] c" w\C3\B6rld" }
@goat.static.2 = private unnamed_addr constant { i32, i32, i32, [0 x i8] } { i32 -1, i32 0, i32 0, [0 x i8] c"" }
define tailcc i64 @goat_entry(ptr %inst) nounwind {
entry:
  %v1 = call ptr @goat.str_join(ptr %inst, ptr @goat.static.0, ptr @goat.static.1)
  %v2 = call ptr @goat.str_slice(ptr %inst, ptr %v1, i64 1, i64 2)
  %v3 = call ptr @goat.str_join(ptr %inst, ptr %v2, ptr @goat.static.2)
  %v4 = getelementptr inbounds i8, ptr %v1, i64 8
  %v5 = load i32, ptr %v4
  %v6 = zext i32 %v5 to i64
  %v7 = getelementptr inbounds i8, ptr %v3, i64 8
  %v8 = load i32, ptr %v7
  %v9 = zext i32 %v8 to i64
  %v10 = getelementptr inbounds i8, ptr %v2, i64 8
  %v11 = load i32, ptr %v10
  %v12 = zext i32 %v11 to i64
  %v13 = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %v9, i64 %v12)
  %v14 = extractvalue { i64, i1 } %v13, 1
  br i1 %v14, label %trap15, label %go16
trap15:
  %v17 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v18 = load ptr, ptr %v17
  %v19 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v20 = load ptr, ptr %v19
  %v21 = getelementptr inbounds %goat_host, ptr %v18, i32 0, i32 9
  %v22 = load ptr, ptr %v21
  call void %v22(ptr %v20, ptr @goat.text.0, i64 23) noreturn nounwind
  unreachable
go16:
  %v23 = extractvalue { i64, i1 } %v13, 0
  %v24 = call { i64, i1 } @llvm.sadd.with.overflow.i64(i64 %v6, i64 %v23)
  %v25 = extractvalue { i64, i1 } %v24, 1
  br i1 %v25, label %trap26, label %go27
trap26:
  %v28 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v29 = load ptr, ptr %v28
  %v30 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v31 = load ptr, ptr %v30
  %v32 = getelementptr inbounds %goat_host, ptr %v29, i32 0, i32 9
  %v33 = load ptr, ptr %v32
  call void %v33(ptr %v31, ptr @goat.text.0, i64 23) noreturn nounwind
  unreachable
go27:
  %v34 = extractvalue { i64, i1 } %v24, 0
  call void @goat.release(ptr %inst, ptr @goat.static.0, i32 0)
  call void @goat.release(ptr %inst, ptr @goat.static.1, i32 0)
  call void @goat.release(ptr %inst, ptr @goat.static.2, i32 0)
  call void @goat.release(ptr %inst, ptr %v1, i32 0)
  call void @goat.release(ptr %inst, ptr %v2, i32 0)
  call void @goat.release(ptr %inst, ptr %v3, i32 0)
  ret i64 %v34
}

define i32 @goat_main(ptr %host, ptr %ctx, ptr %inst) nounwind {
entry:
  %host_version = load i32, ptr %host
  %host_old = icmp ult i32 %host_version, 2
  br i1 %host_old, label %bad_host, label %check_instance
bad_host:
  ret i32 1
check_instance:
  %instance_version = load i32, ptr %inst
  %instance_old = icmp ult i32 %instance_version, 6
  br i1 %instance_old, label %bad_instance, label %run
bad_instance:
  ret i32 2
run:
  %host_slot = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  store ptr %host, ptr %host_slot
  %ctx_slot = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  store ptr %ctx, ptr %ctx_slot
  %v = call tailcc i64 @goat_entry(ptr %inst)
  %print_slot = getelementptr inbounds %goat_host, ptr %host, i32 0, i32 3
  %print = load ptr, ptr %print_slot
  call void %print(ptr %ctx, i64 %v) nounwind
  ret i32 0
}
define internal i32 @goat.class_bytes(i32 %class) nounwind alwaysinline {
  %small = icmp ule i32 %class, 32
  %by_small = shl i32 %class, 3
  %shift = sub i32 %class, 24
  %by_large = shl i32 1, %shift
  %bytes = select i1 %small, i32 %by_small, i32 %by_large
  ret i32 %bytes
}

define internal ptr @goat.alloc(ptr %inst, i32 %size) nounwind {
entry:
  %too_big = icmp ugt i32 %size, 1073741824
  br i1 %too_big, label %exhausted, label %sized
exhausted:
  %stop.full.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 2, ptr %stop.full.at
  %host.full.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.full = load ptr, ptr %host.full.at
  %ctx.full.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.full = load ptr, ptr %ctx.full.at
  %trap.full.at = getelementptr inbounds %goat_host, ptr %host.full, i32 0, i32 9
  %trap.full = load ptr, ptr %trap.full.at
  call void %trap.full(ptr %ctx.full, ptr @goat.text.1, i64 29) noreturn nounwind
  unreachable
sized:
  %rounded = add i32 %size, 7
  %aligned = and i32 %rounded, -8
  %tiny = icmp ult i32 %aligned, 16
  %bytes = select i1 %tiny, i32 16, i32 %aligned
  %is_small = icmp ule i32 %bytes, 256
  %small_class = lshr i32 %bytes, 3
  %below = sub i32 %bytes, 1
  %zeros = call i32 @llvm.ctlz.i32(i32 %below, i1 false)
  %large_class = sub i32 56, %zeros
  %class = select i1 %is_small, i32 %small_class, i32 %large_class
  %block_bytes = call i32 @goat.class_bytes(i32 %class)
  %head.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 12, i32 %class
  %head = load ptr, ptr %head.at
  %has_free = icmp ne ptr %head, null
  br i1 %has_free, label %pop, label %bump
pop:
  %head_rc = load i32, ptr %head
  %written = icmp ne i32 %head_rc, 0
  br i1 %written, label %corrupt, label %unlink
corrupt:
  %stop.stale.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 6, ptr %stop.stale.at
  %host.stale.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.stale = load ptr, ptr %host.stale.at
  %ctx.stale.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.stale = load ptr, ptr %ctx.stale.at
  %trap.stale.at = getelementptr inbounds %goat_host, ptr %host.stale, i32 0, i32 9
  %trap.stale = load ptr, ptr %trap.stale.at
  call void %trap.stale(ptr %ctx.stale, ptr @goat.text.2, i64 33) noreturn nounwind
  unreachable
unlink:
  %link.at = getelementptr inbounds i8, ptr %head, i64 8
  %next = load ptr, ptr %link.at
  store ptr %next, ptr %head.at
  br label %ready
bump:
  %fresh_block = call ptr @goat.refill(ptr %inst, i32 %class)
  br label %ready
ready:
  %block = phi ptr [ %head, %unlink ], [ %fresh_block, %bump ]
  store i32 1, ptr %block
  %class.at = getelementptr inbounds i8, ptr %block, i64 4
  store i32 %class, ptr %class.at
  %live.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 1
  %live = load i32, ptr %live.at
  %live1 = add i32 %live, 1
  store i32 %live1, ptr %live.at
  %count.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 11
  %count = load i64, ptr %count.at
  %count1 = add i64 %count, 1
  store i64 %count1, ptr %count.at
  ret ptr %block
}

define internal ptr @goat.refill(ptr %inst, i32 %class) nounwind {
entry:
  %block_bytes = call i32 @goat.class_bytes(i32 %class)
  %span = zext i32 %block_bytes to i64
  %host.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host = load ptr, ptr %host.at
  %ctx.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx = load ptr, ptr %ctx.at
  %refill.at = getelementptr inbounds %goat_host, ptr %host, i32 0, i32 21
  %refill = load ptr, ptr %refill.at
  %block = call ptr %refill(ptr %ctx, ptr %inst, i64 %span) nounwind
  %none = icmp eq ptr %block, null
  br i1 %none, label %full, label %take
full:
  %stop.over.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 2, ptr %stop.over.at
  %host.over.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.over = load ptr, ptr %host.over.at
  %ctx.over.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.over = load ptr, ptr %ctx.over.at
  %trap.over.at = getelementptr inbounds %goat_host, ptr %host.over, i32 0, i32 9
  %trap.over = load ptr, ptr %trap.over.at
  call void %trap.over(ptr %ctx.over, ptr @goat.text.1, i64 29) noreturn nounwind
  unreachable
take:
  ret ptr %block
}

define internal void @goat.free(ptr %inst, ptr %block) nounwind {
entry:
  %rc = load i32, ptr %block
  %held = icmp ne i32 %rc, 0
  br i1 %held, label %twice, label %go
twice:
  %stop.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 6, ptr %stop.twice.at
  %host.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.twice = load ptr, ptr %host.twice.at
  %ctx.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.twice = load ptr, ptr %ctx.twice.at
  %trap.twice.at = getelementptr inbounds %goat_host, ptr %host.twice, i32 0, i32 9
  %trap.twice = load ptr, ptr %trap.twice.at
  call void %trap.twice(ptr %ctx.twice, ptr @goat.text.3, i64 31) noreturn nounwind
  unreachable
go:
  %class.at = getelementptr inbounds i8, ptr %block, i64 4
  %class = load i32, ptr %class.at
  %bytes = call i32 @goat.class_bytes(i32 %class)
  %payload = getelementptr inbounds i8, ptr %block, i64 8
  %rest = sub i32 %bytes, 8
  %rest64 = zext i32 %rest to i64
  call void @llvm.memset.p0.i64(ptr %payload, i8 -2, i64 %rest64, i1 false)
  %head.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 12, i32 %class
  %head = load ptr, ptr %head.at
  %link.at = getelementptr inbounds i8, ptr %block, i64 8
  store ptr %head, ptr %link.at
  store ptr %block, ptr %head.at
  %live.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 1
  %live = load i32, ptr %live.at
  %live1 = sub i32 %live, 1
  store i32 %live1, ptr %live.at
  ret void
}

define internal void @goat.drop_loop(ptr %inst, ptr %first, i32 %first_id) nounwind {
entry:
  br label %loop
loop:
  %object = phi ptr [ %first, %entry ], [ %next, %pop ]
  %id = phi i32 [ %first_id, %entry ], [ %next_id, %pop ]
  %pending = phi i32 [ 0, %entry ], [ %link, %pop ]
  switch i32 %id, label %leaf [ ]
leaf:
  br label %release
release:
  %remaining = phi i32 [ %pending, %leaf ]
  call void @goat.free(ptr %inst, ptr %object)
  %empty = icmp eq i32 %remaining, 0
  br i1 %empty, label %done, label %pop
pop:
  %heap.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 5
  %heap = load ptr, ptr %heap.at
  %scaled = zext i32 %remaining to i64
  %offset = shl i64 %scaled, 3
  %next = getelementptr inbounds i8, ptr %heap, i64 %offset
  %link = load i32, ptr %next
  store i32 0, ptr %next
  %pad.at = getelementptr inbounds i8, ptr %next, i64 4
  %pad = load i32, ptr %pad.at
  %next_id = lshr i32 %pad, 8
  %class = and i32 %pad, 255
  store i32 %class, ptr %pad.at
  br label %loop
done:
  ret void
}

define internal void @goat.retain(ptr %p) nounwind alwaysinline {
  %rc = load atomic i32, ptr %p monotonic, align 4
  %immortal = icmp eq i32 %rc, -1
  br i1 %immortal, label %done, label %inc
inc:
  %old = atomicrmw add ptr %p, i32 1 monotonic
  br label %done
done:
  ret void
}

define internal void @goat.release(ptr %inst, ptr %p, i32 %id) nounwind alwaysinline {
entry:
  %rc = load atomic i32, ptr %p monotonic, align 4
  %immortal = icmp eq i32 %rc, -1
  br i1 %immortal, label %done, label %live
live:
  %freed = icmp eq i32 %rc, 0
  br i1 %freed, label %twice, label %dec
twice:
  %stop.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 6, ptr %stop.twice.at
  %host.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.twice = load ptr, ptr %host.twice.at
  %ctx.twice.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.twice = load ptr, ptr %ctx.twice.at
  %trap.twice.at = getelementptr inbounds %goat_host, ptr %host.twice, i32 0, i32 9
  %trap.twice = load ptr, ptr %trap.twice.at
  call void %trap.twice(ptr %ctx.twice, ptr @goat.text.3, i64 31) noreturn nounwind
  unreachable
dec:
  %n = atomicrmw sub ptr %p, i32 1 release
  %dead = icmp eq i32 %n, 1
  br i1 %dead, label %drop, label %done
drop:
  fence acquire
  call void @goat.drop_loop(ptr %inst, ptr %p, i32 %id)
  br label %done
done:
  ret void
}

define internal ptr @goat.str_copy(ptr %inst, ptr %bytes, i32 %len) nounwind {
  %sum = add i32 %len, 12
  %huge = icmp ugt i32 %len, 1073741824
  %total = select i1 %huge, i32 -1, i32 %sum
  %s = call ptr @goat.alloc(ptr %inst, i32 %total)
  %len.at = getelementptr inbounds i8, ptr %s, i64 8
  store i32 %len, ptr %len.at
  %dst = getelementptr inbounds i8, ptr %s, i64 12
  %n = zext i32 %len to i64
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %bytes, i64 %n, i1 false)
  ret ptr %s
}

define internal ptr @goat.str_join(ptr %inst, ptr %a, ptr %b) nounwind {
entry:
  %la.at = getelementptr inbounds i8, ptr %a, i64 8
  %la = load i32, ptr %la.at
  %lb.at = getelementptr inbounds i8, ptr %b, i64 8
  %lb = load i32, ptr %lb.at
  %a_empty = icmp eq i32 %la, 0
  br i1 %a_empty, label %keep_b, label %check_b
keep_b:
  call void @goat.retain(ptr %b)
  ret ptr %b
check_b:
  %b_empty = icmp eq i32 %lb, 0
  br i1 %b_empty, label %keep_a, label %build
keep_a:
  call void @goat.retain(ptr %a)
  ret ptr %a
build:
  %wa = zext i32 %la to i64
  %wb = zext i32 %lb to i64
  %sum = add i64 %wa, %wb
  %huge = icmp ugt i64 %sum, 1073741824
  %len = trunc i64 %sum to i32
  %with_header = add i32 %len, 12
  %total = select i1 %huge, i32 -1, i32 %with_header
  %s = call ptr @goat.alloc(ptr %inst, i32 %total)
  %len.at = getelementptr inbounds i8, ptr %s, i64 8
  store i32 %len, ptr %len.at
  %head = getelementptr inbounds i8, ptr %s, i64 12
  %from_a = getelementptr inbounds i8, ptr %a, i64 12
  call void @llvm.memcpy.p0.p0.i64(ptr %head, ptr %from_a, i64 %wa, i1 false)
  %tail = getelementptr inbounds i8, ptr %head, i64 %wa
  %from_b = getelementptr inbounds i8, ptr %b, i64 12
  call void @llvm.memcpy.p0.p0.i64(ptr %tail, ptr %from_b, i64 %wb, i1 false)
  ret ptr %s
}

define internal ptr @goat.str_slice(ptr %inst, ptr %s, i64 %start, i64 %count) nounwind {
entry:
  %len.at = getelementptr inbounds i8, ptr %s, i64 8
  %len = load i32, ptr %len.at
  %len.int = zext i32 %len to i64
  %below = icmp slt i64 %count, 0
  br i1 %below, label %negative, label %check_start
negative:
  %host.negative.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.negative = load ptr, ptr %host.negative.at
  %ctx.negative.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.negative = load ptr, ptr %ctx.negative.at
  %trap.negative.at = getelementptr inbounds %goat_host, ptr %host.negative, i32 0, i32 9
  %trap.negative = load ptr, ptr %trap.negative.at
  call void %trap.negative(ptr %ctx.negative, ptr @goat.text.4, i64 37) noreturn nounwind
  unreachable
check_start:
  %early = icmp slt i64 %start, 0
  br i1 %early, label %before, label %check_end
before:
  %host.before.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.before = load ptr, ptr %host.before.at
  %ctx.before.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.before = load ptr, ptr %ctx.before.at
  %trap.before.at = getelementptr inbounds %goat_host, ptr %host.before, i32 0, i32 9
  %trap.before = load ptr, ptr %trap.before.at
  call void %trap.before(ptr %ctx.before, ptr @goat.text.5, i64 33) noreturn nounwind
  unreachable
check_end:
  %room = sub i64 %len.int, %start
  %start_past = icmp ugt i64 %start, %len.int
  %count_past = icmp ugt i64 %count, %room
  %outside = or i1 %start_past, %count_past
  br i1 %outside, label %past, label %cut
past:
  %host.past.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.past = load ptr, ptr %host.past.at
  %ctx.past.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.past = load ptr, ptr %ctx.past.at
  %trap.past.at = getelementptr inbounds %goat_host, ptr %host.past, i32 0, i32 9
  %trap.past = load ptr, ptr %trap.past.at
  call void %trap.past(ptr %ctx.past, ptr @goat.text.6, i64 40) noreturn nounwind
  unreachable
cut:
  %start32 = trunc i64 %start to i32
  %count32 = trunc i64 %count to i32
  %end = add i32 %start32, %count32
  %start_in = icmp ult i32 %start32, %len
  br i1 %start_in, label %peek_start, label %check_tail
peek_start:
  %sl.i = zext i32 %start32 to i64
  %sl.off = add i64 %sl.i, 12
  %sl.at = getelementptr inbounds i8, ptr %s, i64 %sl.off
  %sl.byte = load i8, ptr %sl.at
  %sl.high = and i8 %sl.byte, -64
  %sl = icmp ne i8 %sl.high, -128
  br i1 %sl, label %check_tail, label %cuts
check_tail:
  %end_in = icmp ult i32 %end, %len
  br i1 %end_in, label %peek_end, label %copy
peek_end:
  %el.i = zext i32 %end to i64
  %el.off = add i64 %el.i, 12
  %el.at = getelementptr inbounds i8, ptr %s, i64 %el.off
  %el.byte = load i8, ptr %el.at
  %el.high = and i8 %el.byte, -64
  %el = icmp ne i8 %el.high, -128
  br i1 %el, label %copy, label %cuts
cuts:
  %host.cuts.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %host.cuts = load ptr, ptr %host.cuts.at
  %ctx.cuts.at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %ctx.cuts = load ptr, ptr %ctx.cuts.at
  %trap.cuts.at = getelementptr inbounds %goat_host, ptr %host.cuts, i32 0, i32 9
  %trap.cuts = load ptr, ptr %trap.cuts.at
  call void %trap.cuts(ptr %ctx.cuts, ptr @goat.text.7, i64 35) noreturn nounwind
  unreachable
copy:
  %from.i = zext i32 %start32 to i64
  %from.off = add i64 %from.i, 12
  %from = getelementptr inbounds i8, ptr %s, i64 %from.off
  %made = call ptr @goat.str_copy(ptr %inst, ptr %from, i32 %count32)
  ret ptr %made
}

