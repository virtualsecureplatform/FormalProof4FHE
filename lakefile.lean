import Lake

open Lake DSL

package FormalProof4FHE where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩,
    ⟨`warningAsError, true⟩
  ]

require VCVio from "vendor/VCVio"
require Arklib from "vendor/ArkLib"

lean_lib BEEP where
  srcDir := "vendor/BEEP/lean"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, false⟩
  ]

@[default_target]
lean_lib FormalProof4FHE

lean_lib FormalProof4FHETest

/-- Native parameter screening and Lean certificate generation. -/
lean_exe «pbs-check» where
  root := `scripts.PBSCheck
