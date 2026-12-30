import FormalProof4FHE.LWE.GSWOneCircularLevelPrefixSecurity

/-! # Parity coordinates indexed by subsets of a seed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CompactParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds

open Parity (combine flipBy)
open ParityGrid (parity get)
open GridMoments (indices realize)
open Tangent.Clique.Direct.Reorder.Block.Fixed

/-! ## A single coordinate for every parity of at most r seed bits -/

section

abbrev Slots (d r : ℕ) := {S : Finset (Fin d) // S.card ≤ r}

section
variable {n d r : ℕ}
local notation "Axis" => Option (Fin d)
local notation "Seed" => Bits d
local notation "Key" => Bits n
local notation "Pos" => Fin n
local notation "Cell" => Finset (Fin d)
local notation "Sets" => Slots d r
variable (ι : Slots d r ↪ Fin n)

noncomputable def list (U : Cell) := (realize U).choose

theorem list_eq (U : Cell) : indices (list U) = U :=
  (realize U).choose_spec.2

theorem same (x : Seed) {w v : List Axis} (h : indices w = indices v) :
    parity w (get x) = parity v (get x) := by
  have ht := (GridMoments.evaluate x w).trans
    (by rw [h,← GridMoments.evaluate x v])
  cases hw : parity w (get x) <;> cases hv : parity v (get x) <;>
    simp_all [GridMoments.sign,GridMoments.bit]

noncomputable def code (x : Seed) : Key :=
  Function.extend ι (fun p ↦ parity (list p.val) (get x)) (fun _ ↦ false)

theorem at_slot (x : Seed) (p : Sets) :
    code ι x (ι p) = parity (list p.val) (get x) :=
  ι.injective.extend_apply _ _ _

theorem outside (x : Seed) (i : Pos) (hi : i ∉ Set.range ι) :
    code ι x i = false := Function.extend_apply' _ _ _ hi

theorem short (w : List Axis) (hw : w.length ≤ r) :
    ∃ i : Pos, ∀ x, code ι x i = parity w (get x) := by
  let S : Sets := ⟨indices w,(GridMoments.size w).trans hw⟩
  refine ⟨ι S, fun x ↦ ?_⟩
  rw [at_slot]
  exact same x (list_eq _)

noncomputable def word (i : Pos) : List Axis :=
  if h : i ∈ Set.range ι then list h.choose.val else []

theorem entry (x : Seed) (i : Pos) : code ι x i = parity (word ι i) (get x) := by
  unfold word
  split
  · rename_i hi
    exact (congrArg (code ι x) hi.choose_spec.symm).trans (at_slot ι x hi.choose)
  exact outside ι x i (by assumption)

noncomputable def encode (l : Key) (x : Seed) := combine (code ι x) l

def belongs (l s : Key) := ∃ x, encode ι l x = s

noncomputable def seed (l s : Key) :=
  if h : belongs ι l s then h.choose else fun _ : Fin d ↦ false

theorem decode (l s : Key) (h : belongs ι l s) : encode ι l (seed ι l s) = s := by
  rw [seed,dite_eq_left h]
  exact h.choose_spec

theorem untouched (l s : Key) (h : belongs ι l s) (i : Pos) (hi : i ∉ Set.range ι) :
    s i = l i := by
  obtain ⟨x,rfl⟩ := h
  simp [encode,Parity.combine,outside ι x i hi]

theorem injective (hr : 1 ≤ r) (l : Key) : Function.Injective (encode ι l) := by
  intro x y h
  funext i
  obtain ⟨j,hj⟩ := short ι [some i] (by simpa using hr)
  have he := congrFun h j
  simp only [encode,Parity.combine,hj] at he
  cases hz : l j <;> simpa [ParityGrid.parity,ParityGrid.get,hz] using he

theorem uniform (F : Key → ℝ) :
    (𝔼 s, F s) = 𝔼 l, 𝔼 x, F (encode ι l x) := by
  rw [Finset.expect_comm]
  conv_lhs => rw [← Finset.expect_const (ι := Bits d) Finset.univ_nonempty (𝔼 s, F s)]
  exact Finset.expect_congr rfl fun x _ ↦
    (Fintype.expect_equiv (flipBy (code ι x)) _ F (fun l ↦ rfl)).symm

end

end

/-! ## Counting the required coordinates by a weighted subset sum -/

section
variable {n d r m : ℕ}

theorem polynomial (d : ℕ) (x : ℝ) :
    (∑ s : Finset (Fin d), x^s.card) = (x+1)^d := by
  simpa only [Finset.prod_const,Finset.powerset_univ,Finset.card_univ,Fintype.card_fin]
    using (Finset.prod_add_one (f := fun _ : Fin d ↦ x) Finset.univ).symm

theorem weighted (d r : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    (Fintype.card (Slots d r) : ℝ) * x^r ≤ (x+1)^d := by
  let A := Finset.univ.filter (fun s : Finset (Fin d) ↦ s.card ≤ r)
  have he : Fintype.card (Slots d r) = A.card := Fintype.card_subtype _
  rw [← polynomial,he,← nsmul_eq_mul,← Finset.sum_const]
  exact (Finset.sum_le_sum (fun s hs ↦ pow_le_pow_of_le_one hx h
    (Finset.mem_filter.mp hs).2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity))

theorem count (hm : 1 ≤ m) (hd : d ≤ r*m) :
    Fintype.card (Slots d r) ≤ (3*m)^r := by
  have hp : 0 < (m:ℝ) := by positivity
  have h₁ : 1/(m:ℝ) ≤ 1 := by rw [div_le_iff₀ hp,one_mul]; exact_mod_cast hm
  have hw := weighted d r (by positivity) h₁
  have hb : (1/(m:ℝ)+1)^d ≤ (3:ℝ)^r := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
    rw [← Real.exp_nat_mul]
    have hd' : (d:ℝ)*(1/m) ≤ (r:ℝ)*1 := by
      rw [← mul_div_assoc,mul_one,mul_one,div_le_iff₀ hp]
      exact_mod_cast hd
    refine (Real.exp_monotone hd').trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hw
  have he := (div_le_iff₀ (pow_pos hp r)).mp (hw.trans hb)
  rw [← mul_pow] at he
  exact_mod_cast he

theorem place (hm : 1 ≤ m) (hd : d ≤ r*m) (h : (3*m)^r ≤ n) :
    Nonempty (Slots d r ↪ Fin n) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  exact (count hm hd).trans h

end

end FormalProof4FHE.LWE.GSWOneCircular.CompactParity
