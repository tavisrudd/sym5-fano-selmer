export SOURCE_DATE_EPOCH = 1796083200
export FORCE_SOURCE_DATE = 1

TEXSHELL ?= nix develop .\#manuscript --command
LATEXMK ?= $(TEXSHELL) latexmk
LATEXMK_FLAGS ?= -xelatex -interaction=nonstopmode -halt-on-error
PYTHON ?= nix shell nixpkgs\#python3 -c python3
SOURCE := sym5_fano_selmer.tex

.PHONY: all check lint manuscript warnings clean distclean

all: lint manuscript

check: lint manuscript warnings

lint:
	$(PYTHON) verification/lint_tex_spacing.py $(SOURCE) sections/*.tex

manuscript: $(SOURCE) sections/*.tex refs.bib period-refs.bib packet-refs.bib deformation-refs.bib boundary-refs.bib
	$(PYTHON) verification/lint_tex_spacing.py $(SOURCE) sections/*.tex
	$(LATEXMK) $(LATEXMK_FLAGS) $(SOURCE)

warnings: manuscript
	@if grep -En 'Overfull|Underfull|LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' sym5_fano_selmer.log; then \
		exit 1; \
	fi

.PHONY: visual visual-update
visual visual-update:
	nix develop --no-write-lock-file .\#manuscript-pdf --command \
		env SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=$(FORCE_SOURCE_DATE) TZ=UTC \
		python3 visual_proof/build.py $(if $(filter visual-update,$@),--update)

clean:
	$(LATEXMK) -c $(SOURCE)

distclean:
	$(LATEXMK) -C $(SOURCE)
