{
  description = "my-semantics: software development knowledge formalized in Lean 4";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    # okfq is not in nixpkgs; its nixpkgs branch serves prebuilt release binaries.
    okfq = {
      url = "github:sonesuke/okfq/nixpkgs";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    {
      nixpkgs,
      flake-utils,
      okfq,
      ...
    }:
    flake-utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs {
          inherit system;
          overlays = [ okfq.overlays.default ];
        };
      in
      {
        # okfq validates, checks links of and formats the OKF bundle in Knowledge/;
        # nixfmt, statix and deadnix format and lint the Nix files;
        # elan installs the Lean toolchain pinned in lean-toolchain.
        devShells.default = pkgs.mkShell {
          packages = [
            pkgs.okfq
            pkgs.nixfmt
            pkgs.statix
            pkgs.deadnix
            pkgs.elan
          ];
        };

        formatter = pkgs.nixfmt;
      }
    );
}
