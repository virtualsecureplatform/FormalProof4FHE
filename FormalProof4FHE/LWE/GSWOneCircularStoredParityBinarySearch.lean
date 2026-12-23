import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryCompletion

/-! # Polynomial-size search for a whole binary kernel vector -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinarySearch
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)

open BinaryMatrix (Col vector table)
open BinaryCompletion (first extend Solves digits)
local notation "read" => unpack (native k) (publicSamples k)
local notation "D" => BinarySystem.width k


open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has adder)
open IntervalCover.Circuit.Gates.Validation (select every)
local notation "W" => width k
local notation "S" => Circuit.wires k

def prefixCost (n b : ℕ) := b+n*(b+1+1)+1
def digitCost (n w b : ℕ) := n*(w*(b+0+1)+adder w)
def cost (n w b : ℕ) := b + prefixCost n b + 1 + digitCost n w b

noncomputable def budget (B : Polynomial ℕ) :=
  let n := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X + 1)^2
  B + (B+n*(B+1+1)+1) + 1 + n*(w*(B+0+1)+w*(4*w+2))

theorem budget_eval (B : Polynomial ℕ) :
    (budget B).eval k = cost N W (B.eval k) := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    Tangent.Clique.Direct.Flip.Original.size_eq]
  rfl

variable {b : ℕ} (f : Guess k) (hf : ∀ i : Fin (dimension k), Builds (Circuit.wires k) {fun v ↦ f v i} b)
include hf

theorem flag (i : Fin N) :
    Builds S {fun v ↦ first k (f v) i} (prefixCost N b) := by
  have he (j : Fin N) : Builds S {fun v ↦ decide (j < i → f v j = false)} (b+1) := by
    by_cases h : j < i
    · have he (v : View k) : decide (j < i → f v j = false) = !(f v j) := by simp [h]
      simp only [he]
      exact combine (hf j) (.constant _ false) fun a _ ↦ !a
    simp only [h,false_implies,decide_true]
    exact .budget (.constant _ _) (Nat.zero_le _)
  have h := every (fun j v ↦ j < i → f v j = false) he
  rw [Fintype.card_fin] at h
  have e (v : View k) : first k (f v) i = (f v i && @decide (∀ j, j < i → f v j = false) Fintype.decidableForallFintype) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BinaryCompletion.first,Bool.and_eq_true,decide_eq_true_eq]
  simp only [e]
  exact combine (hf i) h (· && ·)

theorem coord (j : Fin L) (l : Fin D) :
    Builds S {fun v ↦ digits k (TopBit.phase k (f v) (read v).1 j) l} (digitCost N W b) := by
  have ht (i : Fin N) : Has S W (fun v ↦ binaryEmbed (f v) i * (read v).1 i (atRow j))
      (W*(b+0+1)) := by
    simp only [binaryEmbed,ite_mul,one_mul,zero_mul]
    refine select (hf i) (f := fun v ↦ (read v).1 i (atRow j)) (a := 0) ?_
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(some i,atRow j,u),rfl⟩,rfl⟩
  have ha := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
    (show q = 2^W by unfold modulus; rfl) _ ht Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ha
  have hl : l.val < W := l.isLt.trans_le (Nat.sub_le _ _)
  unfold digitCost
  rw [← Nat.add_zero (N * _)]
  apply Builds.series ha
  apply Builds.wires
  apply Set.singleton_subset_iff.mpr
  refine ⟨⟨l.val,hl⟩,?_⟩
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true hl,Bool.true_and,digits,TopBit.phase,vecMul,dotProduct]

theorem compile (c : Col k) :
    Builds S {fun v ↦ extend k v (f v) c} (cost N W b) := by
  unfold cost
  rcases c with i | (⟨⟩ | (i | (i | (i | ⟨j,l⟩))))
  · exact (hf i).budget (by omega)
  · exact .budget (.constant _ true) (Nat.zero_le _)
  · exact (combine (hf i) (.constant _ false) fun a _ ↦ !a).budget (by omega)
  · exact (flag k f hf i).budget (by omega)
  · exact (combine (hf i) (flag k f hf i) fun a b ↦ a && !b).budget (by omega)
  exact (coord k f hf j l).budget (by omega)

omit hf

abbrev Solver := View k → Col k → Bool

def lift (v : View k) := extend k v (f v)

def project (g : Solver k) : Guess k := fun v i ↦ g v (Sum.inl i)

noncomputable def hit (g : Solver k) (v : View k) : ℝ := if Solves k v (g v) then 1 else 0

open Digits.Relation (instanceView)

noncomputable def success (g : Solver k) :=
  Fibers.conditioned k (fun s B ↦ Conditional.mean k (fun x ↦ hit k g (instanceView k s B x)))

theorem forward (g : Solver k) :
    success k g ≤ BinaryMatrix.success k (project k g) := by
  refine Finset.expect_le_expect fun B _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono k fun x ↦ ?_
  unfold hit BinaryMatrix.hit
  split
  next h =>
    rw [ite_eq_left (show BinaryMatrix.Solution k _ (project k g (instanceView k s B x)) from ⟨_,rfl,h⟩)]
  split <;> norm_num

theorem reverse (hk : 1 ≤ k) :
    BinaryMatrix.success k f ≤ success k (lift k f) := by
  refine Finset.expect_le_expect fun B _ ↦ Finset.expect_le_expect fun s _ ↦
    Trace.mono k fun x ↦ ?_
  unfold hit BinaryMatrix.hit
  split
  next h =>
    unfold lift
    rw [ite_eq_left (BinaryCompletion.complete k _ _ ((BinaryMatrix.projection k hk _ _).mp h))]
  split <;> norm_num

def Secure : Prop :=
  ∀ (B : Polynomial ℕ) (g : ∀ j, Solver j),
    (∀ j l, Builds (Circuit.wires j) {fun x ↦ g j x l} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (g j)))

theorem oneWay_iff : OneWay ↔ Secure := by
  rw [BinaryMatrix.oneWay_iff]
  constructor
  · intro h B g hg
    refine negligible_of_le ?_ (h B (fun j ↦ project j (g j)) (fun j i ↦ hg j (Sum.inl i)))
    exact fun j ↦ ENNReal.ofReal_le_ofReal (forward j (g j))
  intro h B g hg
  have hs : ∀ j l, Builds (Circuit.wires j) {fun x ↦ lift j (g j) x l} ((budget B).eval j) := by
    intro j l
    rw [budget_eval]
    exact compile j _ (hg j) l
  refine negligible_of_eventuallyLE ?_ (h (budget B) (fun j ↦ lift j (g j)) hs)
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ENNReal.ofReal_le_ofReal (reverse j (g j) hj)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Secure :=
  (circular_iff_oneWay hl).trans oneWay_iff

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinarySearch
