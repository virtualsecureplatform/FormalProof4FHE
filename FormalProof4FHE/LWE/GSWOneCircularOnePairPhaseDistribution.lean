import FormalProof4FHE.LWE.GSWOneCircularPhaseBatchSecurity

/-! # Simultaneous phase accuracy from one designated pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OnePairPhase
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (rows)
open NativeTriangle (move)
open RecycleVariance (error)
open FreeSet (aux)

open FirstMask (draw)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PhaseBatch (success)

/-! ## Permuting one pair through an ordinary batch -/

section
variable {m : ℕ}

/-- Transport an ordered pair to another ordered pair with two swaps. -/
theorem send {i j x y : Fin m} (hi : i < j) (hx : x < y) :
    ∃ e : Equiv.Perm (Fin m), e i = x ∧ e j = y := by
  let E := Equiv.swap i x
  have he : E i = x := Equiv.swap_apply_left _ _
  have hn : x ≠ E j := by rw [← he]; exact E.injective.ne hi.ne
  refine ⟨E.trans (Equiv.swap (E j) y),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hn hx.ne]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

noncomputable def route {i j : Fin m} (h : i < j) (c : Triangle.Index m) :=
  (send h (ChoiceTable.pair_lt c)).choose

end

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))

variable (e : Equiv.Perm (Fin (aux k)))

def rekey : Equiv.Perm Ks := e.symm.arrowCongr (Equiv.refl Bool)

def rows : Equiv.Perm As where
  toFun A := Matrix.of fun i j ↦ A (e i) j
  invFun A := Matrix.of fun i j ↦ A (e.symm i) j
  left_inv A := Matrix.ext fun _ _ ↦ by simp
  right_inv A := Matrix.ext fun _ _ ↦ by simp

def change (X : Tr) : Tr := (rows k e X.1,X.2)

theorem dot (s : Ks) (u : I → R) :
    binaryEmbed s ⬝ᵥ (u ∘ e.symm) = binaryEmbed (rekey k e s) ⬝ᵥ u := by
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun i ↦ (binaryEmbed s : I → R) i * (u ∘ e.symm) i)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem fixed (s : Ks) (A : As) (f : Ys) :
    change k e (draw s f A) = draw (rekey k e s) f (rows k e A) := by
  apply Prod.ext
  · rfl
  change binaryEmbed s ᵥ* A + f = binaryEmbed (rekey k e s) ᵥ* rows k e A + f
  refine congrArg (· + f) (funext fun j ↦ ?_)
  have ht := dot k e s (fun i ↦ rows k e A i j)
  simpa only [Function.comp_def,rows,Equiv.coe_fn_mk,Matrix.of_apply,
    Equiv.apply_symm_apply] using! ht

theorem distribution (J₀ : Ks → Tr → ℝ) :
    (𝔼 s : Ks, expectation (trial s) (fun X ↦ J₀ (rekey k e s) (change k e X))) =
      𝔼 s : Ks, expectation (trial s) (J₀ s) := by
  refine Fintype.expect_equiv (rekey k e) _ _ fun s ↦ ?_
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (rows k e) _ _ fun A ↦ ?_
  exact congrArg (expectation errors) (funext fun f ↦ congrArg _ (fixed k e s A f))

end

/-! ## Putting the designated output into every product position -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "Z" => IntervalOrdinary.correction k
local notation "D" => WideCenter.room k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def target (i j : I) (s : Ks) : R := -((2:R)^b * binaryEmbed s i * binaryEmbed s j)

def Good (i j : I) (s : Ks) (Y : Row) :=
  B + (LatticeCrypto.centeredRepr (Y.2 - binaryEmbed s ⬝ᵥ Y.1 - target k i j s)).natAbs ≤ D

noncomputable def miss (i j : I) (U : Map) (s : Ks) (X : Tr) : ℝ :=
  if Good k i j s (U X) then 0 else 1

noncomputable def error (i j : I) (U : Map) :=
  𝔼 s : Ks, expectation (trial s) (miss k i j U s)

variable {i j : Fin (aux k)} (h : i < j)

noncomputable def forward (U : Map) (X : Tr) (c : Col) :=
  U (change k (route h c) X)

noncomputable def table (U : Map) (X : Tr) : Tr :=
  (Matrix.of fun r c ↦ (forward k h U X c).1 ((route h c).symm r),
    fun c ↦ (forward k h U X c).2)

theorem move (s : Ks) (c : Col) :
    target k i j (rekey k (route h c) s) = Z s c := by
  have he : route h c i = (Half.pair c).1 ∧ route h c j = (Half.pair c).2 :=
    (send h (ChoiceTable.pair_lt c)).choose_spec
  obtain ⟨u,v₀,hu,rfl⟩ := Triangle.covers c
  rw [Half.pair_rank] at he
  rw [IntervalOrdinary.entry]
  simp only [target,binaryEmbed,rekey,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.symm_symm,Equiv.refl_apply,he.1,he.2]

theorem fits (U : Map) (s : Ks) (X : Tr) (c : Col) :
    Good k i j (rekey k (route h c) s) (forward k h U X c) ↔
      B + (LatticeCrypto.centeredRepr
        ((PhaseBatch.phase k s (table k h U X) - Z s) c)).natAbs ≤ D := by
  rw [Good,move,← dot]
  rfl

noncomputable def bad (U : Map) (s : Ks) (X : Tr) (c : Col) :=
  miss k i j U (rekey k (route h c) s) (change k (route h c) X)

theorem mean (U : Map) (c : Col) :
    (𝔼 s : Ks, expectation (trial s) fun X ↦ bad k h U s X c) = error k i j U :=
  distribution k (route h c) (miss k i j U)

end

/-! ## Charging imperfect outputs without assuming independence -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)

variable {i j : Fin (aux k)} (h : i < j) (U : IntervalTriangle.Table k →
  (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k)))

theorem point (s : Ks) (X : Tr) :
    1 ≤ PhaseBatch.mark k s (table k h U X) + ∑ c, bad k h U s X c := by
  have hn (c : Col) (_ : c ∈ Finset.univ) : 0 ≤ bad k h U s X c := by
    unfold bad miss
    split <;> norm_num
  unfold PhaseBatch.mark
  split
  next => exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
  next ht =>
    unfold PhaseBatch.Fits at ht
    push Not at ht
    obtain ⟨c,hc⟩ := ht
    rw [zero_add]
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ c))
    unfold bad miss
    split
    next hg => exact False.elim (hc.not_ge ((fits k h U s X c).mp hg))
    exact le_rfl

theorem exchange {α β : Type} [Fintype α] [Fintype β] (P : ProbComp α) (f : α → β → ℝ) :
    (expectation P fun x ↦ ∑ i, f x i) = ∑ i, expectation P (fun x ↦ f x i) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem union :
    1 ≤ success k (table k h U) + (n:ℝ) * error k i j U := by
  have hh (s : Ks) := UniversalShuffle.integrate (trial s) (point k h U s)
  have he := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ hh s)
  simp only [expectation_const,expectation_add,exchange,Finset.expect_add_distrib,
    Finset.expect_sum_comm,mean,Finset.expect_const Finset.univ_nonempty,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.OnePairPhase
