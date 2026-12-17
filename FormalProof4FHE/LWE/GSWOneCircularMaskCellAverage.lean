import FormalProof4FHE.LWE.GSWOneCircularMaskCell

/-! # Averaging over one fresh scalar in a hidden column -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
open Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView

variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "Coins" => Fin (errorCount g n p) → ZMod q
local notation "J" => jointLayout g n p

def modify (c : Fin M) (z : ZMod q) (X : StoredView g n p) :=
  storeTranscript g (readView g (maskingView g X) + shift g p {c} (fun _ ↦ z))

theorem entry (c u : Fin M) (i : Fin n) (z : ZMod q) :
    (shift g p {c} (fun _ ↦ z)).1 i u =
      if u = c ∧ (J).coordinate c = some i then z * (J).weight c else 0 := by
  by_cases h : u = c <;> simp [shift, pad, maskShift, h]

theorem bodies (S : Groups M) (y : Coins) : (shift g p S y).2 = 0 := rfl

theorem aligned (S : Groups M) (i : Fin M) (X : StoredView g n p) :
    evalDist (($ᵗ ZMod q) >>= fun z ↦ averaged g p D S (modify g p i z X)) =
      evalDist (averaged g p D (insert i S) X) := by
  unfold averaged Color.mix
  rw [evalDist_bind_bind_swap]
  let K := fun (y : Coins) (z : ZMod q) ↦
    test g p D (insert i S) (y + fun c ↦ if c = i then z else 0) X
  refine Eq.trans (b := evalDist (($ᵗ (Coins)) >>= fun y ↦ ($ᵗ ZMod q) >>= K y)) ?_ ?_
  · refine evalDist_bind_congr' _ fun y ↦ ?_
    let E := Equiv.subRight (if i ∈ S then (0 : ZMod q) else y i)
    conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    refine evalDist_bind_congr' _ fun z ↦ ?_
    have he : shift g p {i} (fun _ ↦ z) + shift g p S y =
        shift g p (insert i S) (y + fun c ↦ if c = i then E z else 0) := by
      unfold shift
      rw [← pad_add]
      apply congrArg (pad g p)
      funext c
      by_cases h : c = i
      · subst c
        by_cases hi : i ∈ S <;> simp [E, hi]; abel
      simp [h]
    simp only [K, test, modify, readView_storeTranscript, add_assoc, he]
  · rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ ZMod q) (by simp)]
    refine evalDist_bind_congr' _ fun z ↦ ?_
    let E := Equiv.addRight (fun c : Fin M ↦ if c = i then z else (0 : ZMod q))
    exact evalDist_bind_bijective_uniform_cross E E.bijective
      (fun y ↦ test g p D (insert i S) y X)

noncomputable def rise {m : ℕ} (F : Groups m → ℝ) (S : Groups m) :=
  F S - 𝔼 i, F (insert i S)

variable [NeZero (errorCount g n p)]

def one : ProbComp (StoredView g n p) := do
  let X ← real g n p χ
  let i ← $ᵗ Fin M
  let z ← $ᵗ ZMod q
  return modify g p i z X

theorem single_gap (S : Groups M) :
    delta (real g n p χ) (one (n := n) χ g p) (averaged g p D S) = rise (value χ g p D) S := by
  rw [delta, rise, value]
  apply congrArg (score (real g n p χ) (averaged g p D S) - ·)
  unfold score one
  simp only [bind_assoc, pure_bind, value]
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  simp_rw [probOutput_congr rfl (evalDist_bind_congr' (real g n p χ) (aligned g p D S _))]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell
