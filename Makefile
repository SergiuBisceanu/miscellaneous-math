PYTHON ?= python3
SPIN = papers/two-icosahedra
FIGS = $(SPIN)/figures
PAPERS = $(patsubst %/paper.tex,%/paper.pdf,$(wildcard papers/*/paper.tex))
READING = $(patsubst %/reading.tex,%/reading.pdf,$(wildcard papers/*/reading.tex))

.PHONY: all papers check checks figures proofs audit check-mixed
all: papers proofs
papers: $(PAPERS) $(READING)

papers/%/reading.pdf: papers/%/reading.tex papers/%/paper.pdf
	cd $(@D) && tectonic reading.tex

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && tectonic paper.tex

papers/fourteen-covers/paper.pdf: $(wildcard papers/fourteen-covers/*.tex)
papers/triangular-finiteness/paper.pdf: $(wildcard papers/triangular-finiteness/*.tex)

$(SPIN)/paper.pdf: $(SPIN)/references.tex $(FIGS)/rectangles.pdf $(FIGS)/sections.pdf $(FIGS)/tangents.pdf

check: checks
checks:
	$(PYTHON) -B checks/faces.py
	$(PYTHON) -B checks/face_product.py
	$(PYTHON) -B checks/pencils.py
	$(PYTHON) -B checks/chs_check.py
	$(PYTHON) -B checks/verify.py
	$(PYTHON) -B checks/triangular.py

check-mixed:
	@set -e; temp=$$(mktemp -d); trap 'rm -f "$$temp/test" "$$temp/results"; rmdir "$$temp"' EXIT; \
	$(CXX) -O3 -std=c++17 checks/triangular-finiteness/mixed.cpp -o "$$temp/test"; \
	"$$temp/test" > "$$temp/results"; \
	diff -u checks/triangular-finiteness/mixed.txt "$$temp/results"

figures:
	cd $(FIGS) && $(PYTHON) -B rectangles.py
	cd $(FIGS) && $(PYTHON) -B tangents.py
	cd $(FIGS) && $(PYTHON) -B sections.py
	cd $(FIGS) && $(PYTHON) -B tracks.py
	cd $(FIGS) && $(PYTHON) -B sections_plot.py

proofs:
	lake build

audit: proofs
	lake env lean Audit.lean
