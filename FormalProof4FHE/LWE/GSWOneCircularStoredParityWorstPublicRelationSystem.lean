import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryAuxiliary
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelation

/-! # Any short kernel vector of the full public system -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.System
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

open Sum (inl inr)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has BatchSize)
open IntervalCover.Circuit.Gates.Validation (residue residueCost)
abbrev Coord := Unit ⊕ (Fin N ⊕ Fin pub)
abbrev Vec := Coord k → R
abbrev Algorithm := View k → Vec k

def table (X : Batch k) : Matrix (Fin pub) (Coord k) R :=
  Matrix.fromCols (fun i _ ↦ X.2 (row i))
    (-Matrix.fromCols (fun i j ↦ X.1 j (row i)) 1)

def headPair (y : Vec k) : PairVec k :=
  (y (inl ()),fun i ↦ y (inr (inl i)))

def tailVec (y : Vec k) (i : Fin pub) := y (inr (inr i))

def remVec (X : Batch k) (w : PairVec k) : Fin pub → R :=
  (w.1 • X.2 - w.2 ᵥ* X.1) ∘ row

def extend (X : Batch k) (w : PairVec k) : Vec k :=
  Sum.elim (fun _ ↦ w.1) (Sum.elim w.2 (remVec k X w))

theorem kernel_iff (X : Batch k) (y : Vec k) :
    table k X *ᵥ y = 0 ↔ remVec k X (headPair k y) = tailVec k y := by
  let a := y (inl ())
  let x := (headPair k y).2
  let b : Matrix (Fin pub) Unit R := fun i _ ↦ X.2 (row i)
  let A : Matrix (Fin pub) (Fin N) R := fun i j ↦ X.1 j (row i)
  have h : y = Sum.elim (fun _ ↦ a) (Sum.elim x (tailVec k y)) := by
    funext i
    rcases i with _|_|_ <;> rfl
  change Matrix.fromCols b (-Matrix.fromCols A 1) *ᵥ y = 0 ↔ _
  conv_lhs => rw [h,Matrix.fromCols_mulVec_sumElim,Matrix.neg_mulVec,
    Matrix.fromCols_mulVec_sumElim,Matrix.one_mulVec,← sub_eq_add_neg,sub_eq_zero,
    add_comm (A *ᵥ x),← sub_eq_iff_eq_add]
  have he : b *ᵥ (fun _ ↦ a) - A *ᵥ x = remVec k X (headPair k y) := by
    funext i
    simp only [remVec,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mulVec,vecMul,headPair,b,A,a,x]
    rw [dotProduct_comm _ (fun _ ↦ y (inl ())),dotProduct_comm _ (fun j ↦ y (inr (inl j)))]
    simp [dotProduct]
  rw [he]

def validVec (X : Batch k) (y : Vec k) :=
  y ≠ 0 ∧ (∀ i, (centeredRepr (y i)).natAbs ≤ E) ∧ table k X *ᵥ y = 0

theorem project (X : Batch k) (y : Vec k) (h : validVec k X y) :
    accepts k X (headPair k y) := by
  have he := (kernel_iff k X y).mp h.2.2
  constructor
  · intro hz
    rw [hz] at he
    have ht : tailVec k y = 0 := by rw [← he]; simp [remVec]
    apply h.1
    funext i
    rcases i with _|i|i
    · exact congrArg Prod.fst hz
    · exact congrFun (congrArg Prod.snd hz) i
    exact congrFun ht i
  change narrowBox E (remVec k X (headPair k y))
  rw [he]
  exact fun i ↦ h.2.1 (inr (inr i))

def complete (f : Guess k) : Algorithm k := fun v ↦
  extend k (raw k v) (liftGuess k f v)

theorem valid_complete (f : Guess k) (v : View k)
    (h : accepts k (raw k v) (liftGuess k f v)) :
    validVec k (raw k v) (complete k f v) := by
  refine ⟨fun hz ↦ h.1 (congrArg (headPair k) hz),?_,(kernel_iff k _ _).mpr rfl⟩
  have hu : (centeredRepr (1 : R)).natAbs ≤ E := by
    have hb := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at hb
    exact hb.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  rintro (_|i|j)
  · exact hu
  · change (centeredRepr (binaryEmbed (f v) i : R)).natAbs ≤ E
    cases ha : f v i <;> simp [binaryEmbed,ha,hu]
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le E)
  exact h.2 j

def FitsAll (G : Algorithm k) (a : ℕ) :=
  ∀ i, Has (Circuit.wires k) (width k) (fun v ↦ G v i) a

noncomputable def cost (B : Polynomial ℕ) :=
  let d := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X + 1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  w*(B+0+1) + (d*(w*(B+0+1)+u) + w*(B+B+1+0+1) + u + v + u)

theorem complete_gates (f : Guess k) (B : Polynomial ℕ) (hf : Fits k f (B.eval k)) :
    FitsAll k (complete k f) ((cost B).eval k) := by
  have he : (cost B).eval k = width k * (B.eval k+0+1) + residueCost N (width k) (B.eval k) := by
    simp only [cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      Tangent.Clique.Direct.Flip.Original.size_eq]
    rfl
  unfold FitsAll
  rw [he]
  rintro (_|i|j)
  · exact (lift_small k f hf).1.budget (Nat.le_add_right _ _)
  · exact ((lift_small k f hf).2 i).budget (Nat.le_add_right _ _)
  have hx : BatchSize (Circuit.wires k) (width k) (raw k) 0 := by
    constructor
    · intro i l
      apply Builds.wires
      rintro _ ⟨u,rfl⟩
      exact ⟨_,⟨(some i,l,u),rfl⟩,rfl⟩
    intro l
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨(none,l,u),rfl⟩,rfl⟩
  have hr := residue (native k) pub (show modulus k = 2^width k by unfold modulus; rfl) hx hf (row j)
  have hz (s : Secret k) : StoredParity.signal (native k) pub s (row j) = 0 :=
    GSWMixedRandomization.jointSignal_public _ _ j
  simp only [StoredParity.center,Pi.add_apply,hz,add_zero] at hr
  simp only [complete,extend,liftGuess,Sum.elim_inr,remVec,Function.comp_apply,one_smul,Pi.sub_apply]
  exact hr.budget (Nat.le_add_left _ _)

noncomputable def success (G : Algorithm k) :=
  expectation (real (native k) N pub (fresh k)) fun v ↦
    if validVec k (raw k v) (G v) then (1:ℝ) else 0

theorem sound (G : Algorithm k) :
    success k G ≤ rate k (headPair k ∘ G) := by
  apply Span.mono_E
  intro v
  simp only [Function.comp_apply]
  split
  next h => rw [ite_eq_left (project k _ _ h)]
  split <;> norm_num

theorem completeness (f : Guess k) : wins k f ≤ success k (complete k f) := by
  apply (lower k f).trans
  apply Span.mono_E
  intro v
  split
  next h => rw [ite_eq_left (valid_complete k f v h)]
  split <;> norm_num

def Hardness : Prop :=
  ∀ (B : Polynomial ℕ) (G : ∀ j, Algorithm j), (∀ j, FitsAll j (G j) (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (success j (G j)))

theorem equivalent : OneWay ↔ Hardness := by
  constructor
  · intro ho B G hg
    have hs : ∀ j, Small j (headPair j ∘ G j) (B.eval j) :=
      fun j ↦ ⟨hg j (inl ()),fun i ↦ hg j (inr (inl i))⟩
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (sound j _))
      (oneWay_iff.mp ho B _ hs)
  intro h B F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (completeness j (F j)))
    (h (cost B) (fun j ↦ complete j (F j)) (fun j ↦ complete_gates j _ B (hf j)))

theorem circular_iff_system (hl : Hard dimension) : Circular ↔ Hardness :=
  (circular_iff_oneWay hl).trans equivalent

theorem failure_iff_system (hl : Hard dimension) :
    ¬Circular ↔ ∃ (B : Polynomial ℕ) (G : ∀ j, Algorithm j),
      (∀ j, FitsAll j (G j) (B.eval j)) ∧
      ¬negligible (fun j ↦ ENNReal.ofReal (success j (G j))) := by
  rw [circular_iff_system hl]
  unfold Hardness
  simp only [not_forall,exists_prop]

open Correction.Affine Correction.Affine.Digits

def supportGuess (G : Algorithm k) : Guess k := decode k ∘ headPair k ∘ G

/-- Coefficient values and residuals may depend on every control. Only the
support of the mask coefficients has to ignore the control bodies. -/
def PublicSupport (G : Algorithm k) :=
  ∀ X Y : Batch k, X.1 = Y.1 → (∀ i, X.2 (row i) = Y.2 (row i)) →
    supportGuess k G (save X) = supportGuess k G (save Y)

theorem public_cover (G : Algorithm k) (h : PublicSupport k G) :
    BinaryAuxiliary.Covers k {0} (supportGuess k G) := by
  intro x s
  refine ⟨0,Finset.mem_singleton_self _,by simp [applyShift],h _ _ rfl ?_⟩
  intro i
  have he : cross k s (row i) = 0 := inactive k s _ (public_untouched k i)
  simp [applyShift,he]

theorem public_secure (hl : Hard dimension) (B : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j, FitsAll j (G j) (B.eval j)) (hp : ∀ j, PublicSupport j (G j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) := by
  let W : Polynomial ℕ := (Polynomial.X + 1)^2
  have hw (j : ℕ) : W.eval j = width j := by
    simp only [W,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rfl
  have hf : ∀ j, Fits j (supportGuess j (G j))
      ((B + W + (B + W) + 1 + 1 + 0 + 1).eval j) := by
    intro j
    simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,hw]
    exact decode_small j (headPair j ∘ G j) ⟨hg j (inl ()),fun i ↦ hg j (inr (inl i))⟩
  have hh := BinaryAuxiliary.original (fun j ↦ supportGuess j (G j)) (fun _ ↦ {0}) 1 hl
    (P := B + W + (B + W) + 1 + 1 + 0 + 1) hf (fun j ↦ public_cover j _ (hp j)) (by simp)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hh
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [Filter.eventually_ge_atTop 3] with j hj
  exact ENNReal.ofReal_le_ofReal ((sound j _).trans (upper j _ hj))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.System
