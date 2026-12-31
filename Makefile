PYTHON ?= python3
MDTEXPDF ?= mdtexpdf
PAPER_PDF := discrete-path-cycle-green-diagonal-minimax.pdf

.PHONY: all check force-check c99 figures pdf lean sums verify-sums clean

all: check c99 figures pdf

check: results/verify.txt results/boundary_scan.txt

force-check:
	@mkdir -p results
	$(PYTHON) -B code/verify.py > results/verify.txt
	$(PYTHON) -B code/verify_boundary_scan.py > results/boundary_scan.txt

results/verify.txt: code/verify.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

results/boundary_scan.txt: code/verify_boundary_scan.py
	@mkdir -p results
	$(PYTHON) -B $< > $@
	@tail -n 1 $@

c99:
	bash code/run_c99_cert.sh

figures:
	$(PYTHON) -B code/make_figures.py

pdf: $(PAPER_PDF) intro/intro.pdf

$(PAPER_PDF): paper.md $(wildcard figures/*.png)
	$(MDTEXPDF) convert --read-metadata $< $@

intro/intro.pdf: intro/intro.md $(wildcard figures/*.png)
	cd intro && $(MDTEXPDF) convert --read-metadata intro.md intro.pdf

lean:
	cd lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean

sums:
	find README.md paper.md $(PAPER_PDF) intro code figures lean/DiscreteGreenMinimax lean/DiscreteGreenMinimax.lean lean/Challenge.lean lean/AxiomsCheck.lean lean/lakefile.lean lean/lean-toolchain lean/lake-manifest.json results -maxdepth 2 -type f ! -name SHA256SUMS ! -name '*.pyc' | LC_ALL=C sort | xargs sha256sum > results/SHA256SUMS

verify-sums:
	sha256sum -c --quiet results/SHA256SUMS

clean:
	rm -f $(PAPER_PDF) intro/intro.pdf
