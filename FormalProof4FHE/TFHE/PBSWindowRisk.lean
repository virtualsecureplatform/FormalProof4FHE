module
public import FormalProof4FHE.TFHE.PBSCompensatedGates
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

def live (d i : ℕ) (k : Key) (x : Inputs 1) :=
  ActiveKey (secret k.1) ∧ ∀ j ≤ i, good t b d k x j

def lost (d i : ℕ) (k : Key) (x : Inputs 1) :=
  ActiveKey (secret k.1) ∧ ∃ j ≤ i, ¬good t b d k x j

def risk (d i : ℕ) := (λ₀).real {w | lost t b d i w.1 w.2}

def price (d i : ℕ) :=
  (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (i+1))))

theorem nonnegative (d i : ℕ) : 0 ≤ risk rows t b d i := measureReal_nonneg

theorem monotone (d : ℕ) : Monotone (risk rows t b d) := by
  intro i j hij
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun _ ⟨ha,u,hu,h⟩ => ⟨ha,u,hu.trans hij,h⟩

theorem below (hd : 42 ≤ d) (i : ℕ) : risk rows t b d i ≤ price rows t b d i := by
  rw [price,Merge.experiment]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨_,j,hj,h⟩
  exact (Merge.missed t b hd w.1 w.2 _).mpr ⟨j,Nat.lt_succ_of_le hj,h⟩

theorem above (hd : 42 ≤ d) (i : ℕ) :
    price rows t b d i ≤ 1/2^630 + risk rows t b d i := by
  rw [price,Merge.experiment]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (Overflow.inactive rows) (le_refl (risk rows t b d i))))
  intro w h
  refine or_iff_not_imp_left.mpr fun hh => ⟨not_not.mp hh,?_⟩
  obtain ⟨j,hj,hu⟩ := (Merge.missed t b hd w.1 w.2 _).mp h
  exact ⟨j,Nat.le_of_lt_succ hj,hu⟩
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
