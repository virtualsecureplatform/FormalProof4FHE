import FormalProof4FHE.LWE.GSWOneCircularSampleMixComparison

/-! # Gate and error bounds for mixing a single appended sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleTest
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
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open SampleMix (mix offset reader post)
open OrderRank (choose_size)

/-! ## Polynomial overhead for the extra column and the two independent randomizations -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "w" => width k
local notation "T" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "price" => FirstMask.price d (Nat.choose d 2) (width k)

def inputs (k d : ℕ) : Signals (SampleMix.Input k d) :=
  pull Prod.fst (batch (modulus k) d (Nat.choose d 2) (width k)) ∪
    pull Prod.snd (batch (modulus k) d 1 (width k))
local notation "U" => inputs k d

theorem left : BatchSize U w Prod.fst 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inl ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inl ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

theorem right : BatchSize U w Prod.snd 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inr ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inr ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

theorem circuit (m z : Ys) :
    BatchSize U w (mix m z) (2 * (scaleCost w + adder w)) := by
  have hq : q = 2^w := by unfold modulus; rfl
  constructor
  · intro i j
    exact (plus hq (left.mask i j) (times hq (right.mask i 0) (m j))).budget (by
      unfold scaleCost; omega)
  intro j
  exact (plus hq (left.body j)
    (plus hq (times hq (right.body 0) (m j)) (constant (z j)))).budget (by unfold scaleCost; omega)

theorem read_size (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture U (reader S t F) (2*price+a) := by
  apply choose_size (SampleMix.coins k d S t)
  intro m
  apply choose_size (SampleMix.coins k d S t)
  intro z
  apply TableMoment.grow (NativeCoupled.compose _ (bundle (circuit m z)) h)
  unfold FirstMask.price
  exact le_of_eq (by ring)

theorem post_size (S t : ℕ) (χ : ProbComp R) (u : R) {a : ℕ} {F : Test}
    (h : Mixture T F a) :
    Mixture T (post S t χ u F) (price+a) := by
  apply choose_size χ
  intro f
  apply choose_size (SampleMix.coins k d S t)
  intro m
  apply choose_size (SampleMix.coins k d S t)
  intro z
  exact NativeCoupled.compose _
    (bundle (HintBatches.translate input (0,offset m z (f+u)))) h

end

/-! ## A common polynomial gate bound and the two negligible translation losses -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "N" => dimension k
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "χ" => narrow (FreeSet.index k)
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "U" => inputs (FreeSet.index k) (aux k)

theorem fits (P : Polynomial ℕ) (F : Test) (hf : Mixture T F (P.eval k)) :
    Mixture U (reader S t F) ((FirstMask.budget P).eval k) ∧
    Mixture T (post S t χ H F) ((FirstMask.budget P).eval k) := by
  have h := FirstMask.bound k P
  unfold FirstMask.gates at h
  exact ⟨TableMoment.grow (read_size S t hf) (by omega),
    TableMoment.grow (post_size S t χ H hf) (by omega)⟩

noncomputable def charge := Reduction.loss n S t 1 + Reduction.loss n S t B

noncomputable def poly : Polynomial ℕ := size ^ 2 * ((Polynomial.X+1)^4+2)

theorem estimate {x : ℕ} (hx : x ≤ (k+1)^4) :
    Reduction.loss n S t x ≤ ((poly.eval k:ℕ):ℝ) * (1/2:ℝ)^t := by
  have hm : n ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (IntervalTriangle.room k) _)
  have hs : (S:ℝ) = 2^t := by simp [WideCenter.radius,WideCenter.depth]
  have hu : (x:ℝ) / (2 * (S : ℝ) + 1) ≤ ((k:ℝ)+1)^4 * (1/2:ℝ)^t := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    refine (div_le_div_of_nonneg_right (show (x:ℝ) ≤ (k+1:ℝ)^4 by exact_mod_cast hx)
      (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hs]
    linarith [show (0:ℝ) < 2^t by positivity]
  unfold Reduction.loss
  simp only [poly,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,size_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_one]
  rw [mul_assoc,add_mul]
  exact mul_le_mul (by exact_mod_cast hm) (add_le_add hu le_rfl) (by positivity) (by positivity)

theorem small : negligible (fun i ↦ ENNReal.ofReal (charge i)) := by
  have hh := scaled poly WideCenter.decay
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_) (negligible_ofReal_add hh hh)
  exact add_le_add (estimate i (Nat.succ_le_of_lt (by positivity)))
    (estimate i (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) _))

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleTest
