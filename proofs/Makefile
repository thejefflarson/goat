# Build the mechanized development (ADR 0008, issue #70). See README.md.
#
# `make`              regenerate Goat_ott.v from the Ott source, then compile.
# `make gen`          regenerate Goat_ott.v only.
# `make coq`          compile the committed .v files under rocq.
# `make check-admits` fail unless proofs/**/*.v holds exactly the tracked admits.
# `make gen-grammar`  regenerate Syntax/Grammar.v from grammar/goat.peg.
# `make check-grammar` fail if Syntax/Grammar.v is stale against grammar/goat.peg.
# `make check-assumptions` fail unless every theorem in assumptions.expected is closed (T1 over text rests on the two Unicode parameters alone).
# `make check-names` fail when a top-level name is defined in two files (names.allow lists the intentional ones).
# `make check-axioms` fail on any axiom, parameter or admit outside the lexer's two Unicode parameters.
# `make differential` extract the lexer, the parser, the `?` rewrite and the forms of a list
#                     destructuring, and compare them with the Rust ones.
# `make check-gates` self-check check-names, check-axioms and check-assumptions on injected cheats.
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
CORPUS    = cargo run -q --manifest-path ../Cargo.toml -p goat_testkit --bin corpus
LEXDUMP   = cargo run -q --manifest-path ../Cargo.toml -p goat_parser --example lex_dump
PARSEDUMP = cargo run -q --manifest-path ../Cargo.toml -p goat_parser --example parse_dump

.PHONY: all gen coq ci check-names check-links check-gates check-cache check-gen check-grammar gen-grammar check-assumptions check-axioms check-admits differential clean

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

# Every theorem pinned (fully qualified) in assumptions.expected must rest on no
# axiom and no admit, except the lexer's T1 at the Unicode tables, which rests on
# exactly the two parameters. check-assumptions.py generates the Print
# Assumptions script from that list, so no other file can name a stand-in.
check-assumptions: coq
	@python3 -I check-assumptions.py

# No axiom, parameter or admit in proofs/**/*.v beyond the lexer's two Unicode
# parameters (check-axioms.py, from the .glob files).
check-axioms: coq
	@python3 -I check-axioms.py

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

# One global name per concept: no name is defined in two files (names.allow
# lists the exceptions). Reads the .glob files `coq` leaves behind.
check-names: coq
	@python3 -I check-names.py

# The proven lexer and parser, and the models of the `?` rewrite and of the list forms, are tied to
# the Rust ones by
# running both on the same programs (ADR 0037, decision 6; differential/README.md).
differential: coq
	rm -rf $(DIFF_DIR)
	mkdir $(DIFF_DIR)
	@$(call phase,differential: extract lexer)
	cd $(DIFF_DIR) && rocq compile -R .. Goat -o Lexer.vo ../Extract/Lexer.v
	cp ../differential/lex_driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_lex.mli goat_lex.ml lex_driver.ml -o lex_driver
	$(CORPUS) -- --sources | $(LEXDUMP) > $(DIFF_DIR)/lex.tsv
	@$(call phase,differential: run lexer)
	$(DIFF_DIR)/lex_driver $(DIFF_DIR)/lex.tsv
	@$(call phase,differential: extract parser)
	cd $(DIFF_DIR) && rocq compile -R .. Goat -o Parser.vo ../Extract/Parser.v
	cp ../differential/parse_driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_parse.mli goat_parse.ml parse_driver.ml -o parse_driver
	@$(call phase,differential: run parser)
	$(PARSEDUMP) < $(DIFF_DIR)/lex.tsv > $(DIFF_DIR)/parse.tsv
	$(DIFF_DIR)/parse_driver $(DIFF_DIR)/parse.tsv
	@$(call phase,differential: extract the term models)
	cd $(DIFF_DIR) && rocq compile -R .. Goat -o Terms.vo ../Extract/Terms.v
	cp ../differential/terms.ml ../differential/tries_driver.ml ../differential/chain_driver.ml ../differential/tree_driver.ml $(DIFF_DIR)/
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_terms.mli goat_terms.ml terms.ml tries_driver.ml -o tries_driver
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_terms.mli goat_terms.ml terms.ml chain_driver.ml -o chain_driver
	cd $(DIFF_DIR) && ocamlfind ocamlopt -w -a goat_terms.mli goat_terms.ml terms.ml tree_driver.ml -o tree_driver
	@$(call phase,differential: run the ? rewrite)
	$(CORPUS) -- --tries > $(DIFF_DIR)/tries.tsv
	$(DIFF_DIR)/tries_driver $(DIFF_DIR)/tries.tsv
	@$(call phase,differential: run the list chain)
	$(CORPUS) -- --chain > $(DIFF_DIR)/chain.tsv
	$(DIFF_DIR)/chain_driver $(DIFF_DIR)/chain.tsv
	@$(call phase,differential: run the list matches)
	$(CORPUS) -- --trees > $(DIFF_DIR)/trees.tsv
	$(DIFF_DIR)/tree_driver $(DIFF_DIR)/trees.tsv
	@$(call phase,done)

# A wall-clock marker, so a log shows how long each phase took.
phase = printf '==> %s %s\n' "$$(date +%H:%M:%S)" '$(1)'

check-cache:
	./cache-test.sh

# Self-check for the three gates above: each must reject an injected cheat.
check-gates:
	./gates-test.sh

# Comments cite docs/ by path; a plan that moves must not leave a dead citation.
check-links:
	@python3 -I check-links.py

ci:
	@$(call phase,check-gen)
	@$(MAKE) --no-print-directory check-gen
	@$(call phase,check-grammar)
	@$(MAKE) --no-print-directory check-grammar
	@$(call phase,check-admits)
	@$(MAKE) --no-print-directory check-admits
	@$(call phase,check-links)
	@$(MAKE) --no-print-directory check-links
	@$(call phase,check-cache)
	@$(MAKE) --no-print-directory check-cache
	@$(call phase,check-gates)
	@$(MAKE) --no-print-directory check-gates
	@$(call phase,coq)
	@$(MAKE) --no-print-directory coq
	@$(call phase,check-names)
	@$(MAKE) --no-print-directory check-names
	@$(call phase,check-axioms)
	@$(MAKE) --no-print-directory check-axioms
	@$(call phase,check-assumptions)
	@$(MAKE) --no-print-directory check-assumptions
	@$(MAKE) --no-print-directory differential
# Again, so a step that leaves compiled files beside a source fails a clean checkout too.
	@python3 -I check-axioms.py

clean:
	-$(MAKE) -f CoqMakefile clean 2>/dev/null || true
	rm -f CoqMakefile CoqMakefile.conf CoqMakefile.d .coqdeps.d Goat_ott.gen.v Syntax/Grammar.gen.v
	find . -path ./_differential -prune -o \( -name '*.vo' -o -name '*.vok' -o -name '*.vos' -o -name '*.glob' -o -name '.*.aux' \) -exec rm -f {} +
	rm -rf $(DIFF_DIR)
