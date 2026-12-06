# Build the paper, run the checks, and package the arXiv source.
PAPER = paper/main

.PHONY: all pdf check check-all certify arxiv clean

all: pdf check

pdf:
	cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null && \
	  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
	@echo "built $(PAPER).pdf"

# Fast checks (about 10 s).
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

# Source tarball for arXiv: the .tex alone (bibliography is inline).
arxiv:
	mkdir -p build
	tar -czf build/arxiv-source.tar.gz -C paper main.tex
	@echo "wrote build/arxiv-source.tar.gz"

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc
	rm -rf build code/__pycache__
