; goat native backend: textual LLVM IR

%goat_host = type { i32, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr, ptr }
%goat_instance = type { i32, i32, i32, i32, i32, ptr, i64, ptr, ptr, [8 x i64], i64, i64, [55 x ptr], ptr, ptr, ptr, ptr, i32, i32, ptr, ptr, i32 }
%goat_value = type { i32, i64, i64 }

declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare { i32, i1 } @llvm.sadd.with.overflow.i32(i32, i32)
declare { i32, i1 } @llvm.ssub.with.overflow.i32(i32, i32)

@goat.text.0 = private unnamed_addr constant [36 x i8] c"the program called itself too deeply"
@goat.text.1 = private unnamed_addr constant [23 x i8] c"this number got too big"
@goat.text.2 = private unnamed_addr constant [31 x i8] c"a heap block was released twice"


@goat.static.0 = private unnamed_addr constant { i32, i32, i32, i32, i32, i32 } { i32 -1, i32 0, i32 0, i32 0, i32 ptrtoint (ptr @goat_f4 to i32), i32 0 }, align 8
define fastcc i32 @goat_entry(ptr %inst) nounwind {
entry:
  %v1 = zext i32 0 to i64
  %v2 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v1, ptr %v2
  %v3 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 2
  %v4 = load i32, ptr %v3
  %v5 = add i32 %v4, 1
  store i32 %v5, ptr %v3
  %v6 = icmp ugt i32 %v5, 1024
  br i1 %v6, label %trap7, label %go8
trap7:
  %v9 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 21
  store i32 3, ptr %v9
  %v10 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v11 = load ptr, ptr %v10
  %v12 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v13 = load ptr, ptr %v12
  %v14 = getelementptr inbounds %goat_host, ptr %v11, i32 0, i32 9
  %v15 = load ptr, ptr %v14
  call void %v15(ptr %v13, ptr @goat.text.0, i64 36) noreturn nounwind
  unreachable
go8:
  %v16 = call fastcc i32 @goat_f1(ptr %inst, i32 10, i32 0)
  %v17 = call fastcc i32 @goat.run_tail.i32(ptr %inst, i32 %v16)
  %v18 = load i32, ptr %v3
  %v19 = sub i32 %v18, 1
  store i32 %v19, ptr %v3
  %v20 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 3
  store i32 166, ptr %v20
  %v21 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 4
  store i32 182, ptr %v21
  %v22 = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %v17, i32 0)
  %v23 = extractvalue { i32, i1 } %v22, 1
  br i1 %v23, label %trap24, label %go25
trap24:
  %v26 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v27 = load ptr, ptr %v26
  %v28 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v29 = load ptr, ptr %v28
  %v30 = getelementptr inbounds %goat_host, ptr %v27, i32 0, i32 9
  %v31 = load ptr, ptr %v30
  call void %v31(ptr %v29, ptr @goat.text.1, i64 23) noreturn nounwind
  unreachable
go25:
  %v32 = extractvalue { i32, i1 } %v22, 0
  ret i32 %v32
}

define internal fastcc i32 @goat_f1(ptr %inst, i32 %l0, i32 %l1) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = ptrtoint ptr @goat.static.0 to i64
  %v5 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v4, ptr %v5
  %v6 = zext i32 %l0 to i64
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v6, ptr %v7
  %v8 = zext i32 %l1 to i64
  %v9 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  store i64 %v8, ptr %v9
  %v10 = zext i32 %v3 to i64
  %v11 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 3
  store i64 %v10, ptr %v11
  %v12 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 7
  store i64 ptrtoint (ptr @goat.tail.f2 to i64), ptr %v12
  ret i32 0
}

define internal fastcc i32 @goat_f2(ptr %inst, ptr %l0, i32 %l1) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = icmp slt i32 %l1, 1
  br i1 %v7, label %then8, label %else9
then8:
  %v11 = getelementptr inbounds i8, ptr %l0, i64 8
  %v12 = load i32, ptr %v11
  call void @goat.release(ptr %inst, ptr %l0, i32 %v12)
  br label %join10
else9:
  %v13 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 3
  store i32 55, ptr %v13
  %v14 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 4
  store i32 60, ptr %v14
  %v15 = call { i32, i1 } @llvm.ssub.with.overflow.i32(i32 %l1, i32 1)
  %v16 = extractvalue { i32, i1 } %v15, 1
  br i1 %v16, label %trap17, label %go18
trap17:
  %v19 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v20 = load ptr, ptr %v19
  %v21 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v22 = load ptr, ptr %v21
  %v23 = getelementptr inbounds %goat_host, ptr %v20, i32 0, i32 9
  %v24 = load ptr, ptr %v23
  call void %v24(ptr %v22, ptr @goat.text.1, i64 23) noreturn nounwind
  unreachable
go18:
  %v25 = extractvalue { i32, i1 } %v15, 0
  %v26 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 3
  store i32 62, ptr %v26
  %v27 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 4
  store i32 67, ptr %v27
  %v28 = call { i32, i1 } @llvm.sadd.with.overflow.i32(i32 %v3, i32 1)
  %v29 = extractvalue { i32, i1 } %v28, 1
  br i1 %v29, label %trap30, label %go31
trap30:
  %v32 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 7
  %v33 = load ptr, ptr %v32
  %v34 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 8
  %v35 = load ptr, ptr %v34
  %v36 = getelementptr inbounds %goat_host, ptr %v33, i32 0, i32 9
  %v37 = load ptr, ptr %v36
  call void %v37(ptr %v35, ptr @goat.text.1, i64 23) noreturn nounwind
  unreachable
go31:
  %v38 = extractvalue { i32, i1 } %v28, 0
  %v39 = ptrtoint ptr %l0 to i64
  %v40 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v39, ptr %v40
  %v41 = zext i32 %v25 to i64
  %v42 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v41, ptr %v42
  %v43 = zext i32 %v38 to i64
  %v44 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  store i64 %v43, ptr %v44
  %v45 = zext i32 %v6 to i64
  %v46 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 3
  store i64 %v45, ptr %v46
  %v47 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 7
  store i64 ptrtoint (ptr @goat.tail.c0 to i64), ptr %v47
  ret i32 0
join10:
  %v48 = phi i32 [ %v3, %then8 ]
  ret i32 %v48
}

define internal fastcc i32 @goat_f3(ptr %inst, i32 %l0, i32 %l1) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = zext i32 %l0 to i64
  %v5 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v4, ptr %v5
  %v6 = zext i32 %l1 to i64
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v6, ptr %v7
  %v8 = zext i32 %v3 to i64
  %v9 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  store i64 %v8, ptr %v9
  %v10 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 7
  store i64 ptrtoint (ptr @goat.tail.f1 to i64), ptr %v10
  ret i32 0
}

define internal fastcc i32 @goat_f4(ptr %inst, ptr %env, i32 %l0) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = getelementptr inbounds i8, ptr %env, i64 8
  %v8 = load i32, ptr %v7
  call void @goat.release(ptr %inst, ptr %env, i32 %v8)
  %v9 = zext i32 %l0 to i64
  %v10 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v9, ptr %v10
  %v11 = zext i32 %v3 to i64
  %v12 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v11, ptr %v12
  %v13 = zext i32 %v6 to i64
  %v14 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  store i64 %v13, ptr %v14
  %v15 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 7
  store i64 ptrtoint (ptr @goat.tail.f3 to i64), ptr %v15
  ret i32 0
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
  %raw = call fastcc i32 @goat_entry(ptr %inst)
  %v = call fastcc i32 @goat.run_tail.i32(ptr %inst, i32 %raw)
  %w = sext i32 %v to i64
  %print_slot = getelementptr inbounds %goat_host, ptr %host, i32 0, i32 3
  %print = load ptr, ptr %print_slot
  call void %print(ptr %ctx, i64 %w) nounwind
  ret i32 0
}
define internal fastcc i32 @goat.tail.f1(ptr %inst) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  %v8 = load i64, ptr %v7
  %v9 = trunc i64 %v8 to i32
  %v10 = zext i32 %v9 to i64
  %v11 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v10, ptr %v11
  %v12 = call fastcc i32 @goat_f1(ptr %inst, i32 %v3, i32 %v6)
  ret i32 %v12
}

define internal fastcc i32 @goat.tail.f2(ptr %inst) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = inttoptr i64 %v2 to ptr
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  %v8 = load i64, ptr %v7
  %v9 = trunc i64 %v8 to i32
  %v10 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 3
  %v11 = load i64, ptr %v10
  %v12 = trunc i64 %v11 to i32
  %v13 = zext i32 %v9 to i64
  %v14 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v13, ptr %v14
  %v15 = zext i32 %v12 to i64
  %v16 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v15, ptr %v16
  %v17 = call fastcc i32 @goat_f2(ptr %inst, ptr %v3, i32 %v6)
  ret i32 %v17
}

define internal fastcc i32 @goat.tail.f3(ptr %inst) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = trunc i64 %v2 to i32
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  %v8 = load i64, ptr %v7
  %v9 = trunc i64 %v8 to i32
  %v10 = zext i32 %v9 to i64
  %v11 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v10, ptr %v11
  %v12 = call fastcc i32 @goat_f3(ptr %inst, i32 %v3, i32 %v6)
  ret i32 %v12
}

define internal fastcc i32 @goat.tail.c0(ptr %inst) nounwind {
entry:
  %v1 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  %v2 = load i64, ptr %v1
  %v3 = inttoptr i64 %v2 to ptr
  %v4 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  %v5 = load i64, ptr %v4
  %v6 = trunc i64 %v5 to i32
  %v7 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 2
  %v8 = load i64, ptr %v7
  %v9 = trunc i64 %v8 to i32
  %v10 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 3
  %v11 = load i64, ptr %v10
  %v12 = trunc i64 %v11 to i32
  %v13 = getelementptr inbounds i8, ptr %v3, i64 16
  %v14 = load i64, ptr %v13
  %v15 = inttoptr i64 %v14 to ptr
  %v16 = zext i32 %v9 to i64
  %v17 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 0
  store i64 %v16, ptr %v17
  %v18 = zext i32 %v12 to i64
  %v19 = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 1
  store i64 %v18, ptr %v19
  %v20 = call fastcc i32 %v15(ptr %inst, ptr %v3, i32 %v6)
  ret i32 %v20
}

define internal fastcc i32 @goat.run_tail.i32(ptr %inst, i32 %first) nounwind {
entry:
  br label %check
check:
  %r = phi i32 [ %first, %entry ], [ %next, %run ]
  %at = getelementptr inbounds %goat_instance, ptr %inst, i32 0, i32 9, i32 7
  %p = load i64, ptr %at
  %pending = icmp ne i64 %p, 0
  br i1 %pending, label %run, label %done
run:
  store i64 0, ptr %at
  %fn = inttoptr i64 %p to ptr
  %next = call fastcc i32 %fn(ptr %inst)
  br label %check
done:
  ret i32 %r
}

define internal i32 @goat.class_bytes(i32 %class) nounwind alwaysinline {
  %small = icmp ule i32 %class, 32
  %by_small = shl i32 %class, 3
  %shift = sub i32 %class, 24
  %by_large = shl i32 1, %shift
  %bytes = select i1 %small, i32 %by_small, i32 %by_large
  ret i32 %bytes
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
  call void %trap.twice(ptr %ctx.twice, ptr @goat.text.2, i64 31) noreturn nounwind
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
  call void %trap.twice(ptr %ctx.twice, ptr @goat.text.2, i64 31) noreturn nounwind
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

