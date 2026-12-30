module
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdateMapped
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdatePoints

@[expose] public section
/-! The scaling and point loops and the final call to Claims::powers implement
Residual.add with the same coefficient vector as the transcript. -/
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

namespace Accum
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}

namespace Update
variable (s : Input p) (r : R p)
attribute [local irreducible] generate

def appended : R p := {r with powers := r.powers ++ s.enc.columns s.ids s.β}

theorem append_final (ok : Orbit.Fits s.enc) (lt : p.t+1 < 2^64) :
    Path (frame s r 43) 1 (⟨48,[],appended s r⟩) := by
  intro b
  let m := (frame s r 43).before (vm p) Code.add b 0
  change Code.Entry.has _ (Code.resume 67 48 (show Ans p from do
    let us ← generate s.claims (view s.enc) s.coeffs (cap s.enc) r.powers
    change m {r with powers := us}))
  rw [generate_eq s _ ok lt]
  exact ⟨rfl,rfl,trivial⟩

def fuel (r : R p) :=
  4 + (5*r.terms.length+2) + (6+8*p.t+4) + (5*r.powers.length+2) + 1

def result := r.add (s.β none) s.terms (s.enc.columns s.ids s.β)

theorem path (ok : Orbit.Fits s.enc) (lt : p.t+1 < 2^64) :
    Path (frame s r 0) (fuel r) (⟨48,[],result s r⟩) :=
  ((((scale_start s r).trans (scale_tensors s _)).trans (new_terms s _)).trans
    (scale_powers s _)).trans (append_final s _ ok lt)

def execute :=
  (Code.eval (sourceVM p) Code.add (fuel r+1) (args s) r).map Prod.snd

theorem execute_eq (ok : Orbit.Fits s.enc) (lt : p.t+1 < 2^64) :
    execute s r = some (r.add (s.β none) s.terms (s.enc.columns s.ids s.β)) := by
  let e : Frame p := ⟨48,[],result s r⟩
  have ret : Code.Total (vm p) Code.add e 1 (fun _ r' => r' = result s r) := by
    intro b
    exact ⟨(e.before (vm p) Code.add b 0).slots 0,result s r,rfl,rfl⟩
  have done := ret.after (path s r ok lt) le_rfl
  obtain ⟨v,u,run,hu⟩ := done.use (o := .atBlock 0 (Code.args (args s) r))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [execute,sourceVM_eq]
  unfold Code.eval Code.invoke
  rw [run,hu]
  rfl

end Update

end Accum

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
