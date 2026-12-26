module
public import FormalProof4FHE.TFHE.PBSClippedHit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool) (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

def badStart (k : Key) (x : Inputs 1) := ¬ Merge.good t b d k x 0

theorem trigger (hd : 42 ≤ d) (k : Key) (x : Inputs 1)
    (ha : ActiveKey (secret k.1)) (hs : ¬badStart t b d k x)
    (h : Tilt.failure b t d (chain (m+1)) (Merge.plug (k,x))) :
    early t b m d k (state t b m k x) :=
  located t b m d k x (Overflow.detect t b hd m (k,x) ha (not_not.mp hs)
    ((Merge.missed t b hd k x _).mp h))

theorem split (hd : 42 ≤ d) (w : Edge.Runs) (h : Paired.failure t b c m n d w) :
    (¬ActiveKey (secret w.1.1) ∨ badStart t b d w.1 w.2.1 ∨ badStart t c d w.1 w.2.2) ∨
      issue t b c m n d w := by
  refine or_iff_not_imp_left.mpr fun hs => ?_
  obtain ⟨hk,hv⟩ := not_or.mp hs
  obtain ⟨ha,hb⟩ := not_or.mp hv
  rcases Paired.witness t b c m n d hd w h with hx|hy|hz|he
  · exact Or.inl (trigger t b m d hd _ _ (not_not.mp hk) ha hx)
  · exact Or.inr (Or.inl (trigger t c n d hd _ _ (not_not.mp hk) hb hy))
  · exact False.elim (hk hz)
  exact Or.inr (Or.inr he.2)
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
