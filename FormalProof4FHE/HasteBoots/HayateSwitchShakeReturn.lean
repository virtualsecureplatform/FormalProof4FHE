module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakePath

@[expose] public section
/-! Derive the public hash backend law from the extracted dispatch and
a lane law restricted to the primitive's equal-length domain. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

theorem run_eq (p : Primitive) (f : ℕ → Input) :
    run p f = some (.custom (.outputs ((tab f).map p.hash)),tab f) := by
  apply Code.eval_iff.mpr
  have begun : (enter f).has (Code.invoke (vm p) Code.shakeEight 0 (args f) []) :=
    ⟨rfl,rfl,rfl,trivial⟩
  obtain ⟨bank,seed⟩ := Code.Entry.restart begun
  have h := start_path p f
  cases e : same (tab f) with
  | true =>
    rw [e] at h
    have path := (h.trans (packed_path p f e)).trans (wrap_path p f)
    have step : (done p f 17).has (Code.invoke (vm p) Code.shakeEight 6 (args f) []) := by
      change (done p f 17).has
        ((vm p).run Code.shakeEight (Code.invoke (vm p) Code.shakeEight 0 (args f) []) 6)
      rw [seed]
      exact path bank
    obtain ⟨b,eq⟩ := Code.Entry.restart step
    rw [show 7 = 6 + 1 from rfl,Code.invoke_add,eq]
    rfl
  | false =>
    rw [e] at h
    have path := h.trans (fallback_path p f)
    have step : (done p f 15).has (Code.invoke (vm p) Code.shakeEight 5 (args f) []) := by
      change (done p f 15).has
        ((vm p).run Code.shakeEight (Code.invoke (vm p) Code.shakeEight 0 (args f) []) 5)
      rw [seed]
      exact path bank
    obtain ⟨b,eq⟩ := Code.Entry.restart step
    rw [show 7 = 5 + 2 from rfl,Code.invoke_add,eq]
    rfl

def execute (p : Primitive) (xs : List Input) : Option (List Digest × List Input) := do
  if xs.length = 8 then
    let (.custom (.outputs out),log) ← run p (atOr xs []) | none
    pure (out,log)
  else none

theorem execute_eq (p : Primitive) (xs : List Input) :
    execute p xs = if xs.length = 8 then some (xs.map p.hash,xs) else none := by
  unfold execute
  split
  · next h => rw [run_eq,tab_atOr _ _ h]; rfl
  · rfl

/-- Weight preparation receives only the single-message oracle. The
primitive on uniform lanes is its pointwise lifting. -/
def lift (H : Hash) : Primitive := ⟨H,fun xs => xs.map H,fun _ _ _ => rfl⟩

def backend (p : Primitive) : Backend where
  hash := p.hash
  eight xs := ((execute p xs).map Prod.fst).getD []
  lanes xs n := by simp [execute_eq,n]

theorem backend_eq (p : Primitive) (xs : List Input) (n : xs.length = 8) :
    (backend p).eight xs = xs.map p.hash := (backend p).lanes xs n

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
