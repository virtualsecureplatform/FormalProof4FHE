import FormalProof4FHE.LWE.GSWOneCircularVertexHintSecurity

/-! # Symmetrizing the finite auxiliary noise by independent signs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SignedError
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open PairSyndrome (independent)

/-! ## Fair independent signs on a bounded auxiliary error sampler -/

section
variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Rows" => Bits n
local notation "Ys" => Fin n → ZMod (modulus k)
variable (χ : ProbComp (ZMod (modulus k)))

def act (b : Bool) (x : R) : R := if b then -x else x

theorem twice (b : Bool) (x : R) : act b (act b x) = x := by
  cases b <;> simp [act]

def symmetric : ProbComp R := ($ᵗ Bool) >>= fun b ↦ act b <$> χ
local notation "sym" => symmetric χ

theorem stays (B : ℕ) (h : ∀ x ∈ support χ,
    (LatticeCrypto.centeredRepr x).natAbs ≤ B) :
    ∀ y ∈ support sym, (LatticeCrypto.centeredRepr y).natAbs ≤ B := by
  intro y hy
  simp only [symmetric, map_eq_bind_pure_comp, mem_support_bind_iff,Function.comp_apply,
    mem_support_pure_iff] at hy
  obtain ⟨b,_,x,hx,rfl⟩ := hy
  cases b <;> simpa only [act, Bool.false_eq_true, ↓reduceIte, LatticeCrypto.centeredRepr_natAbs_neg]
    using h x hx

theorem point {α : Type} [Fintype α] [DecidableEq α] (P : ProbComp α) (y : α) :
    expectation P (fun x ↦ if x = y then (1:ℝ) else 0) = Pr[= y | P].toReal := by
  simp [expectation]

theorem mass (y : R) :
    Pr[= y | sym].toReal = 𝔼 b, Pr[= act b y | χ].toReal := by
  rw [← point,symmetric,Span.bind_E,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  rw [expectation_map, ← point]
  have he (x : R) : act b x = y ↔ x = act b y := by
    constructor
    · rintro rfl; rw [twice]
    rintro rfl; rw [twice]
  simp only [he]

def signs (r : Rows) (f : Ys) : Ys := fun i ↦ act (r i) (f i)

theorem involutive (r : Rows) : Function.Involutive (signs (k := k) r) := by
  intro f
  exact funext fun i ↦ twice _ _

def perm (r : Rows) : Equiv.Perm (Ys) :=
  ⟨signs r,signs r,involutive r,involutive r⟩

end

/-! ## Independent sign sampling and invariance for the full auxiliary error vector -/

section
variable {k d n : ℕ}
local notation "Rows" => Bits n
local notation "Ys" => Fin n → ZMod (modulus k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "errs" => ProbComp.sampleIID n χ
local notation "both" => ProbComp.sampleIID n (symmetric χ)

theorem product (f : Fin n → Bool → ℝ) :
    (∏ i, 𝔼 x, f i x) = 𝔼 r : Rows, ∏ i, f i (r i) := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib]
  rw [Fintype.prod_sum (κ := fun _ ↦ Bool) f]
  simp [Bits]

theorem law (f : Ys) :
    Pr[= f | both].toReal = 𝔼 r : Rows, Pr[= signs r f | errs].toReal := by
  simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod,
    mass,signs]
  exact product fun i b ↦ Pr[= act b (f i) | χ].toReal

theorem sample (F : Ys → ℝ) :
    expectation both F = 𝔼 r : Rows, expectation errs (fun f ↦ F (signs r f)) := by
  unfold expectation
  simp only [law,Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun r _ ↦ Fintype.sum_equiv (perm r) _ _ fun f ↦ ?_
  change _ = Pr[= signs r f | errs].toReal * F (signs r (signs r f))
  rw [involutive r f]

theorem action (r t : Rows) (f : Ys) :
    signs r (signs t f) = signs (Parity.combine r t) f := by
  funext i
  simp only [signs,Parity.combine]
  cases r i <;> cases t i <;> simp [act]

theorem symmetric_sample (r : Rows) (F : Ys → ℝ) :
    expectation both (fun f ↦ F (signs r f)) = expectation both F := by
  rw [sample,sample]
  simp only [action]
  exact Fintype.expect_equiv (Parity.flipBy r) _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.SignedError
