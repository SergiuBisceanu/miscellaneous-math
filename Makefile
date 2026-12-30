PYTHON ?= python3
PDF_PYTHON ?= $(PYTHON)
TECTONIC ?= tectonic
GAP ?= gap
TORUS = checks/magnetic-torus
SPIN = papers/two-icosahedra
FIGS = $(SPIN)/figures
PAPERS = $(patsubst %/paper.tex,%/paper.pdf,$(wildcard papers/*/paper.tex))

.PHONY: all papers check checks figures proofs audit check-mixed check-schedules replay-schedules check-matrix replay-matrix replay-pseudogamma replay-rota check-rota replay-torus check-torus replay-clusters check-clusters replay-traces check-traces replay-grid-tower check-grid-tower check-puthoff replay-puthoff replay-moore-pods replay-idempotents replay-interpolation replay-moving-legs replay-logarithm
all: papers proofs
papers: $(PAPERS)

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && $(TECTONIC) paper.tex

papers/magnetic-torus/paper.pdf: papers/magnetic-torus/paper.tex papers/folio-style.tex \
	$(wildcard papers/magnetic-torus/figures/*.pdf) $(TORUS)/embed.py \
	$(wildcard $(TORUS)/results/*.csv $(TORUS)/measurements/*.csv $(TORUS)/axial/*.csv)
	mkdir -p .lake/torus-paper
	cd $(@D) && $(TECTONIC) --outdir ../../.lake/torus-paper paper.tex
	$(PDF_PYTHON) -B $(TORUS)/embed.py .lake/torus-paper/paper.pdf $@

papers/stable-ball/paper.pdf: papers/stable-ball/figures.tex
papers/grid-tower/paper.pdf: papers/grid-tower/figures.tex
papers/markov-traces/paper.pdf: papers/markov-traces/figures.tex
papers/continuous-schedules/paper.pdf: $(wildcard papers/continuous-schedules/figures/*.tex)
papers/fourteen-covers/paper.pdf: $(wildcard papers/fourteen-covers/*.tex)
papers/triangular-finiteness/paper.pdf: $(wildcard papers/triangular-finiteness/*.tex)

$(SPIN)/paper.pdf: $(SPIN)/references.tex $(FIGS)/rectangles.pdf $(FIGS)/sections.pdf $(FIGS)/tangents.pdf

check: checks
checks: check-puthoff check-traces check-clusters check-matrix check-schedules check-rota check-torus
	$(PYTHON) -B checks/faces.py
	$(PYTHON) -B checks/face_product.py
	$(PYTHON) -B checks/pencils.py
	$(PYTHON) -B checks/chs_check.py
	$(PYTHON) -B checks/verify.py
	$(PYTHON) -B checks/triangular.py

papers/puthoff/paper.pdf: $(wildcard papers/puthoff/*.tex papers/puthoff/figures/*.pdf)

LEAN2 ?= $(CURDIR)/Idempotents/toolchain/lean2/bin/lean

replay-logarithm: replay-interpolation replay-moving-legs

replay-moving-legs:
	lake build FrobeniusBoundary
	lake env lean -DwarningAsError=true checks/frobenius-boundary/Audit.lean

replay-interpolation:
	lake build Interpolation
	lake env lean -DwarningAsError=true checks/interpolation/Audit.lean
	lake env lean -DwarningAsError=true --run checks/interpolation/Replay.lean

replay-idempotents:
	LEAN="$(LEAN2)" sh Idempotents/verify.sh

replay-moore-pods:
	lake build MoorePods
	lake env lean -DwarningAsError=true checks/moore-pods/Audit.lean
	lake env lean -DwarningAsError=true --run checks/moore-pods/Replay.lean

check-puthoff:
	$(PYTHON) -B checks/puthoff/check.py

replay-puthoff:
	lake build Puthoff
	lake env lean -DwarningAsError=true checks/puthoff/Audit.lean
	lake env lean -DwarningAsError=true --run checks/puthoff/Replay.lean

check-traces:
	$(PYTHON) -B checks/markov-traces/figures.py

replay-traces:
	lake build MarkovTraces
	lake env lean -DwarningAsError=true checks/markov-traces/Audit.lean
	lake env lean -DwarningAsError=true --run checks/markov-traces/Replay.lean

check-torus:
	$(PYTHON) -B $(TORUS)/audit_data.py

replay-torus: check-torus
	lake build MagneticTorus
	lake env lean -DwarningAsError=true $(TORUS)/Audit.lean
	lake env lean -DwarningAsError=true --run $(TORUS)/Replay.lean
	lake env $(PYTHON) -B $(TORUS)/check_grid.py

check-grid-tower:
	$(GAP) -q -r -A --quitonbreak --nointeract checks/grid-tower/square.g

replay-grid-tower:
	lake build GridTower
	lake env lean -DwarningAsError=true checks/grid-tower/Audit.lean
	lake env lean -DwarningAsError=true --run checks/grid-tower/Replay.lean

check-clusters:
	@set -e; temp=$$(mktemp -d); trap 'rm -f "$$temp/sieve"; rmdir "$$temp"' EXIT; \
	$(CXX) -O3 -std=c++17 checks/clusters/sieve.cpp -o "$$temp/sieve"; \
	$(PYTHON) -B checks/clusters/rank.py "$$temp/sieve"
	$(PYTHON) -B checks/clusters/extend.py
	$(PYTHON) -B checks/clusters/figures.py

replay-clusters:
	lake build Clusters
	lake env lean -DwarningAsError=true checks/clusters/Audit.lean
	lake env lean -DwarningAsError=true --run checks/clusters/Replay.lean

check-rota:
	$(PYTHON) -B checks/rota-pairs/check_prime.py

replay-rota:
	lake build RotaPairs
	lake env lean -DwarningAsError=true checks/rota-pairs/Audit.lean
	lake env lean -DwarningAsError=true --run checks/rota-pairs/Replay.lean

check-matrix:
	$(PYTHON) -B checks/matrix-convolution/check_matrices.py

replay-matrix:
	lake build MatrixConvolution
	lake env lean -DwarningAsError=true checks/matrix-convolution/Dependencies.lean
	lake env lean -DwarningAsError=true --run checks/matrix-convolution/Replay.lean

check-schedules:
	$(PYTHON) -B checks/continuous-schedules/check_figures.py
	$(PYTHON) -B checks/continuous-schedules/check_collisions.py
	$(PYTHON) -B checks/continuous-schedules/check_prescribed.py
	$(PYTHON) -B checks/continuous-schedules/check_extension.py

replay-pseudogamma:
	lake build Pseudo
	lake env lean -DwarningAsError=true checks/pseudogamma/Audit.lean
	lake env lean -DwarningAsError=true checks/pseudogamma/Statements.lean
	lake env lean -DwarningAsError=true --run checks/pseudogamma/Replay.lean

replay-schedules:
	lake build Schedules
	lake env lean -DwarningAsError=true checks/continuous-schedules/Dependencies.lean
	lake env lean -DwarningAsError=true --run checks/continuous-schedules/Replay.lean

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
	lake env lean -DwarningAsError=true checks/WholeIdealCheck.lean
	lake env lean -DwarningAsError=true checks/pseudogamma/Audit.lean
	lake env lean -DwarningAsError=true checks/pseudogamma/Statements.lean
	lake env lean -DwarningAsError=true $(TORUS)/Audit.lean
	lake env lean -DwarningAsError=true checks/clusters/Audit.lean
	lake env lean -DwarningAsError=true checks/interpolation/Audit.lean
	lake env lean -DwarningAsError=true checks/frobenius-boundary/Audit.lean
