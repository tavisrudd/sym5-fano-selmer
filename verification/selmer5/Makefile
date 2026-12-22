WORK ?= /tmp/persistent/tavis/sym5-selmer5

.PHONY: verify full
verify:
	@sha256sum -c --quiet SHA256SUMS
	@nix shell nixpkgs#pari -c gp -fq -s 1G screen5.gp
	@nix shell nixpkgs#pari -c gp -fq -s 1G units5_cert.gp
	@nix shell nixpkgs#pari -c gp -fq check_pair.gp
	@mkdir -p "$(WORK)"
	@nix shell nixpkgs#sage -c sage -python hecke5_cert.py > "$(WORK)/hecke5_cert.json"
	@cmp hecke5_cert.json "$(WORK)/hecke5_cert.json"
	@nix shell nixpkgs#gcc nixpkgs#sage -c bash -c 'g++ -O3 -std=c++17 -I../detectors29 star5.cpp -o "$(WORK)/star5" && sage -python fano5.py "$(WORK)/star5" 353 599 617 > "$(WORK)/fano5.json"'
	@cmp fano5.json "$(WORK)/fano5.json"
	@nix shell nixpkgs#pari -c gp -fq --default parisizemax=4G --default realprecision=80 --default breakloop=0 sym3_selmer5.gp
	@nix shell nixpkgs#sage -c sage -python hecke5_sym3_cert.py
	@nix shell nixpkgs#pari -c gp -fq --default parisizemax=4G --default nbthreads=8 --default realprecision=80 --default breakloop=0 sym5_family_selmer5.gp
	@nix shell nixpkgs#sage -c sage -python hecke5_family_cert.py
	@sha256sum -c --quiet SHA256SUMS
	@echo "selmer5 verification PASSED"

full:
	@nix shell nixpkgs#pari -c gp -fq -s 1G hecke5_moments.gp
	@nix shell nixpkgs#pari -c gp -fq -s 2G --default breakloop=0 hecke5_sym3_moments.gp
	@nix shell nixpkgs#pari -c gp -fq -s 2G --default breakloop=0 hecke5_family_moments.gp
	@$(MAKE) verify
