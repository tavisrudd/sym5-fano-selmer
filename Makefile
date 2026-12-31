export SOURCE_DATE_EPOCH = 1796083200
export FORCE_SOURCE_DATE = 1

TEXSHELL ?= nix develop path:./toolchain\#manuscript --command
LATEXMK ?= $(TEXSHELL) env SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=$(FORCE_SOURCE_DATE) TZ=UTC latexmk
LATEXMK_FLAGS ?= -xelatex -interaction=nonstopmode -halt-on-error
PYTHON ?= nix shell nixpkgs\#python3 -c python3
SOURCE := sym5_fano_selmer.tex

.PHONY: all check lint manuscript warnings clean distclean formal formal-audit

all: lint manuscript

check: formal lint manuscript warnings

lint:
	$(PYTHON) verification/lint_tex_spacing.py $(SOURCE) sections/*.tex

manuscript: $(SOURCE) formal-annotations.tex sections/*.tex refs.bib period-refs.bib packet-refs.bib deformation-refs.bib boundary-refs.bib bounds-refs.bib
	$(PYTHON) verification/lint_tex_spacing.py $(SOURCE) sections/*.tex
	$(LATEXMK) $(LATEXMK_FLAGS) $(SOURCE)

warnings: manuscript
	@if grep -En 'Overfull|Underfull|LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' sym5_fano_selmer.log; then \
		exit 1; \
	fi

.PHONY: visual visual-update formal formal-audit
visual visual-update:
	nix develop --no-write-lock-file path:./toolchain\#manuscript-pdf --command \
		env SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=$(FORCE_SOURCE_DATE) TZ=UTC \
		python3 visual_proof/build.py $(if $(filter visual-update,$@),--update)

clean:
	$(LATEXMK) -c $(SOURCE)

distclean:
	$(LATEXMK) -C $(SOURCE)

formal:
	$(PYTHON) -B lean/verification/check_formal_artifact.py --source-only
	$(PYTHON) -B lean/verification/test_formal_artifact.py

formal-audit:
	@test -n "$(AXIOM_LOG)" || { echo 'Set AXIOM_LOG to the captured Lean audit output'; exit 1; }
	$(PYTHON) -B lean/verification/check_formal_artifact.py --axiom-log "$(AXIOM_LOG)"
