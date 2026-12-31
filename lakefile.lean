import Lake
open Lake DSL

package «lean-gb-signer» where
  version := v!"0.1.0"

lean_lib LeanGB where
  roots := #[`LeanGB]

@[default_target]
lean_exe «lean-gb-signer» where
  root := `Main
