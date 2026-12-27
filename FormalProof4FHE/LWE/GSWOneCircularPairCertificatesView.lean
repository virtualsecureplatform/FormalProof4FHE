import FormalProof4FHE.LWE.GSWOneCircularLocalChangesBounds

/-! # Fractional certificates for views with extra coordinates -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

/-! ## Fractional certificates for the coordinates absent from a public view -/

section

variable {X I V : Type} [Fintype I] (E : X → X → Prop) (detail : X → I → V)

noncomputable def distance (w : I → ℝ) (x y : X) :=
  ∑ i, if detail x i = detail y i then 0 else w i

def Fractional (r : ℕ) (f : X → ℝ) :=
  ∀ x, ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ r ∧
    ∀ y, E x y → f y ≠ f x → 1 ≤ distance detail w x y

def Reads (r : ℕ) (f : X → ℝ) :=
  ∀ x, ∃ V : Finset I, V.card ≤ r ∧
    ∀ y, E x y → (∀ i ∈ V, detail y i = detail x i) → f y = f x

theorem fractional {r : ℕ} {f : X → ℝ} (h : Reads E detail r f) :
    Fractional E detail r f := by
  intro x
  obtain ⟨S,hs,he⟩ := h x
  let w (i : I) : ℝ := if i ∈ S then 1 else 0
  have hw (i : I) : 0 ≤ w i := by unfold w; split <;> norm_num
  refine ⟨w,hw,?_,?_⟩
  · simpa [w] using (show (S.card:ℝ) ≤ r by exact_mod_cast hs)
  intro y hy hf
  have hd : ¬ ∀ i ∈ S, detail x i = detail y i :=
    fun hi ↦ hf (he y hy fun i hh ↦ (hi i hh).symm)
  push Not at hd
  obtain ⟨i,hi,hn⟩ := hd
  unfold distance
  refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ i))
  · simp [hn,w,hi]
  split
  · exact le_rfl
  exact hw _

end

/-! ## Paying only for coordinates touched by a translation -/

section

variable {X I V : Type} [Fintype I] (E : X → X → Prop) (detail : X → I → V)

variable {J : Type} (S : I → Set J)

noncomputable def price (w : I → ℝ) (j : J) := ∑ i, if j ∈ S i then w i else 0

theorem price_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (j : J) : 0 ≤ price S w j :=
  Finset.sum_nonneg fun i _ ↦ by split <;> [exact hw i; exact le_rfl]

theorem mean [Fintype J] {q r : ℝ} (hq : 0 ≤ q) (hs : ∀ i, RareShift.chance (S i) ≤ q)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : (∑ i, w i) ≤ r) :
    (𝔼 j, price S w j) ≤ r*q := by
  unfold price
  rw [Finset.expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hq)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs i) (hw i))
  simp [RareShift.chance,Finset.mul_expect,mul_ite]

variable [AddCommGroup X] (d : J → X)

def Admits : Prop :=
  (∀ x, E x x) ∧ (∀ x y j, E x (y+d j) ↔ E x y) ∧
    ∀ y j i, j ∉ S i → detail (y+d j) i = detail y i

theorem increase (hd : Admits E detail S d) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : X) (j : J) :
    distance detail w x (y+d j) ≤ distance detail w x y + price S w j := by
  unfold distance price
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : j ∈ S i
  · rw [ite_eq_left h]
    split_ifs <;> linarith [hw i]
  rw [ite_eq_right h,add_zero,hd.2.2 y j i h]

theorem local_of_fractional [Fintype J] (hd : Admits E detail S d) {q : ℝ} (hq : 0 ≤ q)
    (hs : ∀ i, RareShift.chance (S i) ≤ q) {r : ℕ} {f : X → ℝ}
    (hf : Fractional E detail r f) :
    LocalChanges.Local d (r*q) f := by
  intro x
  obtain ⟨w,hw,hr,hf⟩ := hf x
  let p (y : X) : ℝ := if E x y then distance detail w x y else 1
  refine ⟨price S w,p,?_,⟨price_nonneg S hw,?_,?_⟩,mean S hq hs hw hr⟩
  · simp [p,hd.1,distance]
  · intro y j
    simp only [p,hd.2.1]
    split
    · exact increase E detail S d hd hw x y j
    exact le_add_of_nonneg_right (price_nonneg S hw j)
  intro y hy
  unfold p
  split
  · next he => exact hf y he (sub_ne_zero.mp hy)
  exact le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.PairCertificates
