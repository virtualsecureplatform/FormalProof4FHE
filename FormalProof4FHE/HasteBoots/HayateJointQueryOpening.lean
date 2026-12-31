module
public import FormalProof4FHE.HasteBoots.HayateJointQueryPacket

@[expose] public section
/-! Dispatch to the appropriate reader after preflight, covering arbitrary malformed and accepted vectors for both roles. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
open Verifier (P)
open HayateWide (Reads)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor}
    {m n : ℕ} {api alt : Backend} {f : Feed} {rest : SetupTail}
    {keys : List Bytes} {A Y : Type} {w : A → Y} {I : Access A Y}

namespace Verifier.Opening

def reader (I : Access A Y) (rest : SetupTail) : Opening a → Reads A Y Outcome
  | .inl pf => pf.reader (switchSource liveRoots a) (keyFormat liveRoots a) I rest false
  | .inr pf => pf.reader (rotateSource liveRoots a) (mainFormat liveRoots a) I rest true

theorem reader_spec (I : Access A Y) (w : A → Y) (rest : SetupTail) (pf : Opening a) :
    (pf.reader I rest).result w = pf.verify (I.api w) (I.coins w) rest ∧
    ∀ t, pf.verify (I.api w) (I.coins w) rest = .done t →
      (pf.reader I rest).cost w ≤ t.total := by
  cases pf with
  | inl pf => exact pf.reader_spec (switchSource liveRoots a) (keyFormat liveRoots a) I w rest false
  | inr pf => exact pf.reader_spec (rotateSource liveRoots a) (mainFormat liveRoots a) I w rest true

theorem rerun {pf : Opening a} (ok : pf.verify api f rest = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    pf.verify alt f rest = .done s := by
  cases pf with
  | inl pf => exact pf.rerun (switchSource liveRoots a) (keyFormat liveRoots a) ok same
  | inr pf => exact pf.rerun (rotateSource liveRoots a) (mainFormat liveRoots a) ok same

end Verifier.Opening

namespace Vectors
variable {b : Fin 1024} {role : Bool} {c : Claim b} {u : Authentication}

def reader (I : Access A Y) (rest : SetupTail) (a : Setup) (role : Bool)
    (c : Claim b) (u : Authentication) : Reads A Y Outcome :=
  ((submit a role c u).map (Verifier.Opening.reader I rest)).getD (.done .reject)

theorem reader_spec (I : Access A Y) (w : A → Y) (rest : SetupTail) (a : Setup)
    (role : Bool) (c : Claim b) (u : Authentication) :
    (reader I rest a role c u).result w = verify (I.api w) (I.coins w) rest a role c u ∧
    ∀ t, verify (I.api w) (I.coins w) rest a role c u = .done t →
      (reader I rest a role c u).cost w ≤ t.total := by
  simp only [reader,verify_eq]
  cases submit a role c u with
  | none => exact ⟨rfl,fun _ h => by contradiction⟩
  | some pf => exact pf.reader_spec I w rest

theorem rerun (ok : verify api f rest a role c u = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    verify alt f rest a role c u = .done s := by
  obtain ⟨pf,sub,pass⟩ := (accepts ..).mp ok
  exact (accepts ..).mpr ⟨pf,sub,Verifier.Opening.rerun pass same⟩

end Vectors

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
