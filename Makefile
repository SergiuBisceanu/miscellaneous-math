PYTHON ?= python3
SPIN = papers/two-icosahedra
FIGS = $(SPIN)/figures
PAPERS = $(patsubst %/paper.tex,%/paper.pdf,$(wildcard papers/*/paper.tex))

.PHONY: all papers check checks figures proofs audit
all: papers proofs
papers: $(PAPERS)

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && tectonic paper.tex

$(SPIN)/paper.pdf: $(SPIN)/references.tex $(FIGS)/rectangles.pdf $(FIGS)/sections.pdf $(FIGS)/tangents.pdf

check: checks
checks:
	$(PYTHON) -B checks/faces.py
	$(PYTHON) -B checks/face_product.py
	$(PYTHON) -B checks/pencils.py
	$(PYTHON) -B checks/chs_check.py
	$(PYTHON) -B checks/verify.py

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
