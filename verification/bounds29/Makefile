SHELL := /bin/bash
.SHELLFLAGS := -eu -o pipefail -c
.PHONY: check regenerate audit
CARGO ?= cargo
export CARGO_TARGET_DIR ?= $(abspath $(HOME)/.cache/selmer29)
export RAYON_NUM_THREADS ?= 6

check:
	sha256sum --quiet -c SHA256SUMS
	cd traces && $(CARGO) test --quiet --locked --release
	cd enclosures && $(CARGO) run --quiet --locked --release | cmp ../expected.txt -

regenerate:
	cd traces && $(CARGO) run --release --locked -- check all
	$(MAKE) check

audit:
	cd traces && $(CARGO) run --release --locked -- audit all
	$(MAKE) check
