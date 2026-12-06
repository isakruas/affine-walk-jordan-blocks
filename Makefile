# Build the paper, run the checks, and package the arXiv source.
PAPER = paper/main

.PHONY: all pdf check check-all certify lean arxiv clean

all: pdf check

pdf:
	cd paper && for i in 1 2 3; do \
	  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null || exit 1; done
	@echo "built $(PAPER).pdf"

# Fast checks (about 20 s).
check:
	python3 code/verify.py
	python3 code/literature_checks.py

# Every check, including the step-by-step proof checks (several minutes).
check-all: check
	python3 code/certify_analyze.py
	python3 code/check_upper.py
	python3 code/independent_upper.py
	python3 code/independent_lower.py
	python3 code/check_lower.py

# Re-run the full certification sweep (about 3-4 minutes on 12 cores; overwrites data/).
certify:
	python3 code/certify.py

# Lean 4 + Mathlib formalization of the paper (needs elan; the toolchain is pinned in
# lean/lean-toolchain and Mathlib in lean/lake-manifest.json). The first command downloads
# the prebuilt Mathlib, so that only this library is compiled.
lean:
	cd lean && lake exe cache get && lake build

# Source tarball for arXiv: the .tex alone (bibliography is inline).
arxiv:
	mkdir -p build
	tar -czf build/arxiv-source.tar.gz -C paper main.tex
	@echo "wrote build/arxiv-source.tar.gz"

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
	rm -rf build code/__pycache__
