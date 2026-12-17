import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleAxes

/-! # Row and column groups sharing one full LWE block per cell -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Interaction Extrapolate Sides Prediction GSWSampling Tangent.Clique

variable {m n d : ℕ}

noncomputable def coefficient (F : Groups m → Groups m → ℝ) (P : Groups m × Groups m) :=
  coeff (fun V ↦ coeff (fun U ↦ F Uᶜ Vᶜ) P.1) P.2

theorem reconstruct (F : Groups m → Groups m → ℝ) (S T : Groups m) :
    F S T = ∑ P : Groups m × Groups m,
      (coefficient F P * avoid P.1 S) * avoid P.2 T := by
  rw [Fintype.sum_prod_type]
  have he := Interaction.expand (fun U ↦ F Uᶜ T) Sᶜ
  simp only [compl_compl] at he
  rw [he]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have ht := Interaction.expand (fun V ↦ coeff (fun W ↦ F Wᶜ Vᶜ) U) Tᶜ
  simp only [compl_compl] at ht
  rw [ht, Finset.sum_mul]
  exact Finset.sum_congr rfl fun V _ ↦ mul_right_comm _ _ _

noncomputable def high (r : ℕ) (F : Groups m → Groups m → ℝ) :=
  ∑ P ∈ Finset.univ.filter (fun P : Groups m × Groups m ↦ r ≤ P.1.card ∧ r ≤ P.2.card),
    coefficient F P * Sides.multiplier 1 r P.2 * Sides.multiplier 1 r P.1

theorem high_eq (r : ℕ) (F : Groups m → Groups m → ℝ) (hn : r^2 ≤ m) :
    Sides.residual 1 r F = high r F :=
  general_survivors 1 r F (coefficient F) Prod.fst Prod.snd (reconstruct F) (by simpa using hn)

variable (fit : d * (m*m) ≤ n)

def cell (i j : Fin m) : Fin d ↪ Fin n where
  toFun a := Fin.castLE fit (finProdFinEquiv (a,finProdFinEquiv (i,j)))
  inj' := by
    intro a b h
    exact congrArg Prod.fst (finProdFinEquiv.injective (Fin.castLE_injective fit h))

def strip (side : Bool) (U : Groups m) : Groups n :=
  U.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
    Finset.univ.map (if side then cell fit i j else cell fit j i)

theorem common (U V : Groups m) (hu : U.Nonempty) (hv : V.Nonempty) :
    d ≤ (strip fit true U ∩ strip fit false V).card := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have hs : Finset.univ.map (cell fit i j) ⊆ strip fit true U ∩ strip fit false V := by
    intro x hx
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩⟩,
       Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩⟩
  simpa using Finset.card_le_card hs

variable {q : ℕ} [NeZero q] (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def surface (U V : Groups m) :=
  gap g p χ D (strip fit true U) (strip fit false V)

def compareAt (U V : Groups m) := Extrapolate.signed 0
  (single h g p D (strip fit true U) (strip fit false V)) (base h g p D)

def challenge (r : ℕ) := runGrid r (point r (compareAt fit h g p D))

theorem comparison (r : ℕ) (hn : r^2 ≤ m) (hr : 0 < r) :
    |Direct.curve g p χ D ∅ - -high r (surface fit g p χ D)| =
      2 * (factor r : ℝ)^2 * LearningWithErrors.realAdvantage (binary d M χ)
        (challenge fit h g p D r) := by
  have he := grid_eq r (LearningWithErrors.distr (binary d M χ))
    (LearningWithErrors.uniformDistr (binary d M χ)) (surface fit g p χ D)
    (Direct.curve g p χ D ∅) (compareAt fit h g p D) hn hr
    (fun V ↦ on_axis g p χ D _ _ (.inl (by simp [strip])))
    (fun U ↦ on_axis g p χ D _ _ (.inr (by simp [strip])))
    (fun U V hu hv ↦ by
      rw [compareAt,delta_signed,single_eq h g p χ D _ _ (common fit U V hu hv),surface]
      ring)
  rw [high_eq r _ hn] at he
  rw [sub_neg_eq_add,add_comm,← he, abs_mul,abs_of_nonneg (by positivity :
    0 ≤ 2 * (factor r : ℝ)^2),advantage_eq_boolDistAdvantage]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
