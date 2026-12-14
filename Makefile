PYTHON ?= python3
PAPER = papers/two-icosahedra
FIGS = $(PAPER)/figures

.PHONY: all papers check figures
all: papers
papers: $(PAPER)/paper.pdf

$(PAPER)/paper.pdf: $(PAPER)/paper.tex papers/folio-style.tex $(FIGS)/rectangles.pdf $(FIGS)/sections.pdf
	cd $(PAPER) && tectonic paper.tex

check:
	$(PYTHON) checks/pencils.py
	$(PYTHON) checks/chs_check.py

figures:
	cd $(FIGS) && $(PYTHON) rectangles.py
	cd $(FIGS) && $(PYTHON) sections.py
	cd $(FIGS) && $(PYTHON) sections_plot.py
