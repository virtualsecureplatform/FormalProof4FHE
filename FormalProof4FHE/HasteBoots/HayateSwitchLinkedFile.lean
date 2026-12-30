module
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedSetup

@[expose] public section
/-! The file-level verifier uses the extracted loader and proof
reader. Each must return a value before the verifier runs. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
open Material (Installed StageData expected readBack)
variable (api : Backend) (arg : Rust.Public) (pf : Rust.Proof) (obj : Installed)
variable (f : Feed) (t : Cursor)

def installedRuns (a : Setup) :=
  match installedFrame api arg pf obj a with
  | none => False
  | some (frame,s) => accepts (engine (config a api f arg.role)).vm 0 (frame.init s) t

theorem installedRuns_iff (a : Setup) (eq : expected api.hash a arg.role = obj) :
    installedRuns api arg pf obj f t a ↔ runs a api f (Parameters.tail a) arg pf t := by
  subst obj
  unfold installedRuns runs
  rw [installedFrame_eq]
  cases prepareFrame api (Parameters.tail a) arg pf a <;> rfl

def loadedRuns := installedRuns api arg pf obj f t (readBack arg.role obj)

theorem loadedRuns_iff (a : Setup) :
    loadedRuns api arg pf (expected api.hash a arg.role) f t ↔
      runs a api f (Parameters.tail a) arg pf t := by
  rw [loadedRuns,installedRuns_iff _ _ _ _ _ _ _ (Material.recovered_exact _ _ _),
    runs_iff,runs_iff,Material.scope _ _ _ _ _ _ (Material.recovered_agrees _ _ _)]

def acceptsFile (file : Bytes) (req : Rust.Request) :=
  ∃ loaded, Material.load api.hash req.statement.role file = some (some loaded) ∧
    ∃ proof, Reader.submission req.proof = some (some proof) ∧ loadedRuns api req.statement proof loaded f t

theorem acceptsFile_iff (file : Bytes) (req : Rust.Request) :
    acceptsFile api f t file req ↔
      ∃ a, Parameters.load file = some a ∧ acceptsRequest a api f (Parameters.tail a) req t := by
  rw [acceptsFile,Material.load_eq]
  cases Parameters.load file <;>
    simp only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq,
      false_and,exists_const,exists_eq_left',acceptsRequest,loadedRuns_iff]
  simp

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
