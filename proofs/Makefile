# Build the mechanized development (ADR 0008, issue #70). See README.md.
#
# `make`              regenerate Goat_ott.v from the Ott source, then compile.
# `make gen`          regenerate Goat_ott.v only.
# `make coq`          compile the committed .v files under rocq.
# `make check-admits` fail unless proofs/**/*.v holds exactly the tracked admits.
# `make gen-grammar`  regenerate Syntax/Grammar.v from grammar/goat.peg.
# `make check-grammar` fail if Syntax/Grammar.v is stale against grammar/goat.peg.
# `make check-assumptions` fail unless every theorem Assumptions.v lists is closed (T1 over text rests on the two Unicode parameters alone).
# `make check-names` fail when a top-level name is defined in two files (names.allow lists the intentional ones).
# `make check-axioms` fail on any axiom, parameter or admit outside the lexer's two Unicode parameters.
# `make differential` extract the proven inference algorithm, the lexer and the parser, and compare them with the Rust checker, lexer and parser.
# `make check-cache` self-check cache.sh on a two-file project.
# `make ci`           check Ott and grammar sync + admit count, compile, check assumptions, differential.
# `make clean`        remove generated build artifacts.
#
# Tools come from an opam switch (Rocq 9.1.1, Ott 0.34, metalib). metalib is on
# Coq's user-contrib path, so no extra -R is needed for it.

OTT         ?= ott
COQMAKEFILE ?= rocq makefile

OTT_SRC   = goat_ln.ott
GEN       = Goat_ott.v
GRAMMAR   = Syntax/Grammar.v
EMIT      = cargo run -q --manifest-path ../Cargo.toml -p goat_parser --example emit_coq
OTT_FLAGS = -coq_lngen true -coq_expand_list_types true
DIFF_DIR  = _differential
CORPUS    = cargo run -q --manifest-path ../Cargo.toml -p goat_checker --example core_corpus
LEXDUMP   = cargo run -q --manifest-path ../Cargo.toml -p goat_parser --example lex_dump
PARSEDUMP = cargo run -q --manifest-path ../Cargo.toml -p goat_parser --example parse_dump

.PHONY: all gen coq ci check-names check-cache check-gen check-grammar gen-grammar check-assumptions check-axioms check-admits differential clean

# No admits are allowed: every proof in proofs/**/*.v must be closed.
EXPECTED_ADMITS = 0

all: gen coq

gen: $(GEN)

$(GEN): $(OTT_SRC)
	$(OTT) -i $(OTT_SRC) -o $(GEN) $(OTT_FLAGS)

# FILETIMES=1 prints "TIME <seconds> <file>" after each compiled file (timeit.sh).
# Unless COQ_CACHE=0, compiled files are restored from, and saved to, the
# shared cache (cache.sh). A cache failure never fails the build, and files
# that compiled before an error are still saved.
coq: CoqMakefile
	@$(if $(filter 0,$(COQ_CACHE)),:,./cache.sh restore || true)
	@rc=0; $(MAKE) -f CoqMakefile $(if $(FILETIMES),TIMECMD="./timeit.sh") || rc=$$?; \
	  $(if $(filter 0,$(COQ_CACHE)),:,./cache.sh save || true); exit $$rc

CoqMakefile: _CoqProject $(GEN) Calculus/OttLemmas.v
	$(COQMAKEFILE) -f _CoqProject -o CoqMakefile

# Reproducibility gate: regenerate into a scratch file and compare. A drift
# here means the committed Goat_ott.v no longer matches goat_ln.ott.
check-gen: $(OTT_SRC)
	$(OTT) -i $(OTT_SRC) -o Goat_ott.gen.v $(OTT_FLAGS)
	@diff -u $(GEN) Goat_ott.gen.v \
	  || { echo "ERROR: $(GEN) is stale; run 'make gen' and commit."; rm -f Goat_ott.gen.v; exit 1; }
	@rm -f Goat_ott.gen.v
	@echo "$(GEN) is in sync with $(OTT_SRC)."

# The grammar enters Coq by generation, never by hand (ADR 0030). A drift here
# means Syntax/Grammar.v no longer matches grammar/goat.peg.
gen-grammar:
	$(EMIT) > $(GRAMMAR)

check-grammar: ../grammar/goat.peg
	$(EMIT) > Syntax/Grammar.gen.v
	@diff -u $(GRAMMAR) Syntax/Grammar.gen.v \
	  || { echo "ERROR: $(GRAMMAR) is stale; run 'make gen-grammar' and commit."; rm -f Syntax/Grammar.gen.v; exit 1; }
	@rm -f Syntax/Grammar.gen.v
	@echo "$(GRAMMAR) is in sync with grammar/goat.peg."

# Every theorem Assumptions.v lists must rest on no axiom and no admit,
# except OPEN_THEOREM, the lexer's T1 at the Unicode tables, which rests on
# exactly the two parameters in OPEN_AXIOMS. The expected count and names come
# from the `Print Assumptions` lines in Assumptions.v, which must match the
# pinned list in $(EXPECTED), so deleting a line there fails.
OPEN_THEOREM = parse_text_denotes_xid
OPEN_AXIOMS  = xid_cont_hi xid_start_hi
EXPECTED     = assumptions.expected

check-assumptions: coq
	@listed=$$(sed -n 's/^Print Assumptions \(.*\)\./\1/p' Assumptions.v); \
	echo "$$listed" | diff -u $(EXPECTED) - || { echo "ERROR: Assumptions.v disagrees with $(EXPECTED); update both on purpose."; exit 1; }; \
	closed=$$(echo "$$listed" | grep -vx '$(OPEN_THEOREM)'); \
	[ "$$closed" != "$$listed" ] || { echo "ERROR: Assumptions.v does not list $(OPEN_THEOREM)"; exit 1; }; \
	want=$$(echo "$$closed" | wc -l | tr -d '[:space:]'); \
	out=$$(rocq compile -R . Goat Assumptions.v) || { echo "$$out"; exit 1; }; \
	n=$$(echo "$$out" | grep -c '^Closed under the global context'); \
	if [ "$$n" != "$$want" ]; then \
	  echo "ERROR: expected $$want closed theorems, found $$n; Assumptions.v lists:" $$closed; \
	  echo "$$out"; exit 1; \
	fi; \
	axioms=$$(echo "$$out" | sed -n '/^Axioms:/,$$p' | grep -v '^Axioms:' | sed 's/ :.*//' | sort | tr '\n' ' '); \
	if [ "$$axioms" != "$(OPEN_AXIOMS) " ]; then \
	  echo "ERROR: $(OPEN_THEOREM) must rest on exactly $(OPEN_AXIOMS), found: $$axioms"; \
	  echo "$$out"; exit 1; \
	fi; \
	echo "check-assumptions: $$want theorems closed: $$(echo $$closed | sed 's/ /, /g'); $(OPEN_THEOREM) rests on $(OPEN_AXIOMS) alone -- ok."

# No axiom, parameter or admit in proofs/**/*.v beyond the lexer's two Unicode
# parameters (check-axioms.sh).
check-axioms:
	@./check-axioms.sh

# Frozen-admit guard: fail if the `Admitted.` count in the sources drifts from
# EXPECTED_ADMITS, so a green proof build never hides an open lemma.
check-admits:
	@n=$$(grep -rn --include='*.v' --exclude-dir=_differential '^Admitted\.' . | wc -l | tr -d '[:space:]'); \
	if [ "$$n" != "$(EXPECTED_ADMITS)" ]; then \
	  echo "ERROR: proofs/**/*.v has $$n 'Admitted.' (expected $(EXPECTED_ADMITS))."; \
	  grep -rn --include='*.v' --exclude-dir=_differential '^Admitted\.' .; \
	  exit 1; \
	fi; \
	echo "check-admits: $$n 'Admitted.' in proofs/**/*.v (expected $(EXPECTED_ADMITS)) -- ok."

# One top-level name per concept: no name is defined in two files (names.allow
# lists the exceptions).
check-names:
	@python3 -I check-names.py

# The proven algorithm is tied to the Rust checker by running both on the same
# programs (ADR 0037, decision 6; differential/README.md).
differential: coq
	@$(call phase,differential: extract inference)
	rm -rf $(DIFF_DIR)
	mkdir $(DIFF_DIR)
	cd $(DIFF_DIR) && rocq compile -R .. Goat ../Extract/Inference.v
	cp ../differential/driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_infer.mli goat_infer.ml driver.ml -o driver
	$(CORPUS) > $(DIFF_DIR)/corpus.tsv
	@$(call phase,differential: run inference)
	$(DIFF_DIR)/driver $(DIFF_DIR)/corpus.tsv
	@$(call phase,differential: loops)
	$(CORPUS) -- --cycles > $(DIFF_DIR)/cycles.tsv
	$(DIFF_DIR)/driver --loops $(DIFF_DIR)/cycles.tsv
	@$(call phase,differential: row fuzzer)
	../differential/rowfuzz/run.sh $(DIFF_DIR)/goat_infer.ml $(DIFF_DIR)/rowfuzz
	@$(call phase,differential: extract lexer)
	cd $(DIFF_DIR) && rocq compile -R .. Goat ../Extract/Lexer.v
	cp ../differential/lex_driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_lex.mli goat_lex.ml lex_driver.ml -o lex_driver
	$(CORPUS) -- --sources | $(LEXDUMP) > $(DIFF_DIR)/lex.tsv
	@$(call phase,differential: run lexer)
	$(DIFF_DIR)/lex_driver $(DIFF_DIR)/lex.tsv
	@$(call phase,differential: extract parser)
	cd $(DIFF_DIR) && rocq compile -R .. Goat ../Extract/Parser.v
	cp ../differential/parse_driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_parse.mli goat_parse.ml parse_driver.ml -o parse_driver
	@$(call phase,differential: run parser)
	$(PARSEDUMP) < $(DIFF_DIR)/lex.tsv > $(DIFF_DIR)/parse.tsv
	$(DIFF_DIR)/parse_driver $(DIFF_DIR)/parse.tsv
	@$(call phase,done)

# A wall-clock marker, so a log shows how long each phase took.
phase = printf '==> %s %s\n' "$$(date +%H:%M:%S)" '$(1)'

# Phases run in order, each after a marker, so the log splits the compile from
# the extraction and the three comparisons.
check-cache:
	./cache-test.sh

ci:
	@$(call phase,check-gen)
	@$(MAKE) --no-print-directory check-gen
	@$(call phase,check-grammar)
	@$(MAKE) --no-print-directory check-grammar
	@$(call phase,check-admits)
	@$(MAKE) --no-print-directory check-admits
	@$(call phase,check-names)
	@$(MAKE) --no-print-directory check-names
	@$(call phase,check-cache)
	@$(MAKE) --no-print-directory check-cache
	@$(call phase,coq)
	@$(MAKE) --no-print-directory coq
	@$(call phase,check-axioms)
	@$(MAKE) --no-print-directory check-axioms
	@$(call phase,check-assumptions)
	@$(MAKE) --no-print-directory check-assumptions
	@$(MAKE) --no-print-directory differential

clean:
	-$(MAKE) -f CoqMakefile clean 2>/dev/null || true
	rm -f CoqMakefile CoqMakefile.conf CoqMakefile.d .coqdeps.d Goat_ott.gen.v Syntax/Grammar.gen.v
	find . -path ./_differential -prune -o \( -name '*.vo' -o -name '*.vok' -o -name '*.vos' -o -name '*.glob' -o -name '.*.aux' \) -exec rm -f {} +
	rm -rf $(DIFF_DIR)
