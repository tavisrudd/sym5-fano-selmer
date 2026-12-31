{
  description = "Pinned toolchain for the symmetric-fifth Fano-cycle Selmer paper";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f system);
    in {
      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs { inherit system; };
          basePackages = with pkgs; [ python3 texliveFull git coreutils ];
        in {
          manuscript = pkgs.mkShell { packages = basePackages; };
          manuscript-pdf = pkgs.mkShell {
            packages = basePackages ++ [ pkgs.poppler-utils ];
          };
          default = pkgs.mkShell { packages = basePackages; };
        });
    };
}
