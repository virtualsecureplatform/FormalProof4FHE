module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameLast

@[expose] public section
/-! The fields and coefficient request combine into the batch
frames. The same coefficients determine the new scalar and residual,
with the new point vector held fixed until the child is entered. -/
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

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {root : Digest} {x : Rust.Round} {v : View (P a j)}
    {child pts : Slot a} {ids : (P a j).Draws} {y : (P a j).Col → K}

def working (pts : Slot a) (r : Residual Goldilocks (P a j)) (value : K) : Pending (Atom a) :=
  ⟨tape,pts,scalar value,.custom (.residual j r)⟩

def updated (v : View (P a j)) (y : (P a j).Col → K) (ids : (P a j).Draws)
    (β : (P a j).Coeff ids) :=
  (encoding liveRoots a j).update v.residual (v.sparse y) ids β

theorem draw_batch {out tp : Slot a} {s : Cursor}
    (call : batchDraw c (h.feed c.api.hash [fieldFrame 9 (claimValues (v.sparse y) ids)])
      (bundle v y ids).cell = some (out,tp,s)) :
    ∃ β, out = .pair (scalar (v.batch y ids β)) (.custom (.coeff j ids β)) ∧ tp = tape ∧
      ∀ w, sample c.api.hash c.feed h (batchFrames (v.sparse y) ids)
        ((channel liveRoots a j).coeff ids).read w = w β s := by
  simp only [batchDraw,bundle,Bundle.cell,Cell.field,elements_vector,scalar,elem] at call
  rw [ite_eq_left (claimValues_length _ _)] at call
  obtain ⟨β,eq,rfl,draw⟩ := offer_eq c call
  rw [weighted_eq] at eq
  exact ⟨β,eq,rfl,draw⟩

theorem reduce_claims (stage : b.stage i = stageAt a j)
    (ok : Active (engine c) b 157 ((185,(bundle v y ids).cell)::
      (carry root v).bound b i (.present (b.stage (i+1)).cell) pts) h t) :
    ∃ β s,
      (∀ w, sample c.api.hash c.feed h (batchFrames (v.sparse y) ids)
        ((channel liveRoots a j).coeff ids).read w = w β s) ∧
      Active (engine c) b 175
        ((working pts (updated v y ids β) (v.batch y ids β)).live b i) s t := by
  obtain ⟨a₁,tp,s,call,more⟩ := claim_fields ok
  obtain ⟨rfl,rfl,hs⟩ := absorb_fields call
  simp only [bundle,elements_vector] at hs
  subst s
  obtain ⟨out,tp,u,call,more⟩ := claim_batch more
  obtain ⟨β,rfl,rfl,draw⟩ := draw_batch (c := c) (h := h) (v := v) (y := y) (ids := ids) call
  obtain ⟨a₂,r,s,call,more⟩ := claim_add more
  rw [stage] at call
  change changeSlot u (add (.custom (.residual j v.residual)) (bundle v y ids).cell
    ((stageAt a j).cell.field 0) (.custom (.coeff j ids β))) = some (a₂,r,s) at call
  rw [add_eq,changeSlot,Option.map_some] at call
  cases call
  exact ⟨β,u,draw,more⟩

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
