import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedGadget

/-! # A matrix containing every original mask and body -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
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
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "Q" => StoredParity.signal (native k) pub
local notation "col" => Fin.natAdd (publicSamples k)

abbrev Coord := Unit ⊕ (Fin N ⊕ (Index k ⊕ Fin M))
abbrev Vec := Coord k → R
abbrev Instance := Matrix (Fin M) (Coord k) R

def table (X : Batch k) : Instance k :=
  Matrix.fromCols (fun i _ ↦ X.2 i)
    (Matrix.fromCols X.1.transpose (-Matrix.fromCols (gadgetBlock k) 1))

def extract (T : Instance k) : Batch k :=
  (fun i j ↦ T j (inr (inl i)),fun j ↦ T j (inl ()))

theorem extract_table (X : Batch k) : extract k (table k X) = X := rfl

def pair (y : Vec k) : PairVec k := (y (inl ()),fun i ↦ -y (inr (inl i)))
def aux (y : Vec k) : Products k := fun i ↦ y (inr (inr (inl i)))
def tailVec (y : Vec k) : Body k := fun j ↦ y (inr (inr (inr j)))

theorem kernel_iff (X : Batch k) (y : Vec k) :
    table k X *ᵥ y = 0 ↔
      (pair k y).1 • X.2 - (pair k y).2 ᵥ* X.1 =
        gadgetBlock k *ᵥ aux k y + tailVec k y := by
  let a := y (inl ())
  let x := fun i ↦ y (inr (inl i))
  let b : Matrix (Fin M) Unit R := fun i _ ↦ X.2 i
  have h : y = Sum.elim (fun _ ↦ a) (Sum.elim x (Sum.elim (aux k y) (tailVec k y))) := by
    funext i
    rcases i with _|_|_|_ <;> rfl
  have hb : b *ᵥ (fun _ ↦ a) = a • X.2 := by
    funext i
    simp [mulVec,b,dotProduct,mul_comm]
  change Matrix.fromCols b (Matrix.fromCols X.1.transpose (-Matrix.fromCols (gadgetBlock k) 1))
    *ᵥ y = 0 ↔ a • X.2 - (-x) ᵥ* X.1 = _
  conv_lhs => rw [h,Matrix.fromCols_mulVec_sumElim,Matrix.fromCols_mulVec_sumElim,
    Matrix.neg_mulVec,Matrix.fromCols_mulVec_sumElim,Matrix.one_mulVec,hb]
  rw [neg_vecMul,sub_neg_eq_add,← sub_eq_add_neg,← add_sub_assoc,sub_eq_zero,
    Matrix.mulVec_transpose]

def validVec (T : Instance k) (y : Vec k) :=
  y ≠ 0 ∧ (∀ i, (centeredRepr (y i)).natAbs ≤ E) ∧ T *ᵥ y = 0

theorem project (hk : 3 ≤ k) (X : Batch k) (y : Vec k) (h : validVec k (table k X) y) :
    accepts k X (pair k y) := by
  have he := (kernel_iff k X y).mp h.2.2
  constructor
  · intro hz
    rw [hz] at he
    have ht : gadgetBlock k *ᵥ aux k y = -tailVec k y := by
      apply eq_neg_of_add_eq_zero_left
      simpa using he.symm
    have ha : aux k y = 0 := by
      apply no_short k hk
      intro j
      rw [ht,Pi.neg_apply,centeredRepr_natAbs_neg]
      exact h.2.1 (inr (inr (inr j)))
    rw [ha,mulVec_zero,eq_comm,neg_eq_zero] at ht
    apply h.1
    funext i
    rcases i with _|i|i|i
    · exact congrArg Prod.fst hz
    · exact neg_eq_zero.mp (congrFun (congrArg Prod.snd hz) i)
    · exact congrFun ha i
    exact congrFun ht i
  intro j
  simp only [Function.comp_apply,he,Pi.add_apply,at_public,zero_add]
  exact h.2.1 (inr (inr (inr (row j))))

def solution (X : Batch k) (s : Secret k) : Vec k :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (-binaryEmbed s)
    (Sum.elim (product k s) (X.2 - StoredParity.center (native k) pub X.1 s)))

theorem planted (s : Secret k) (X : Batch k)
    (hx : X ∈ support (fixedRealView (p := pub) (native k) (fresh k) s)) :
    validVec k (table k X) (solution k X s) := by
  have hv := valid k s X hx
  rw [StoredParity.check,decide_eq_true_eq] at hv
  have hu : (centeredRepr (1 : R)).natAbs ≤ E := by
    have hb := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    rw [Nat.cast_one] at hb
    exact hb.trans (Nat.succ_le_of_lt (by unfold wideRadius GSWOneCircular.weight radius; positivity))
  have hz : (centeredRepr (0 : R)).natAbs ≤ E := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans (Nat.zero_le E)
  refine ⟨?_,?_,(kernel_iff k _ _).mpr ?_⟩
  · have hm : 1 < modulus k := by
      unfold modulus
      exact one_lt_pow₀ (by decide) (by unfold scale; positivity)
    let _ : Fact (1 < modulus k) := ⟨hm⟩
    exact fun he ↦ (one_ne_zero : (1:R) ≠ 0) (congrFun he (inl ()))
  · rintro (_|i|i|j)
    · exact hu
    · change (centeredRepr (-(binaryEmbed s i : R))).natAbs ≤ E
      rw [centeredRepr_natAbs_neg]
      cases ha : s i <;> simp [binaryEmbed,ha,hz,hu]
    · change (centeredRepr (product k s i)).natAbs ≤ E
      unfold product
      split <;> assumption
    exact hv j
  change (1:R) • X.2 - (- -binaryEmbed s) ᵥ* X.1 =
    gadgetBlock k *ᵥ product k s + (X.2 - StoredParity.center (native k) pub X.1 s)
  rw [neg_neg,one_smul,signal_product,StoredParity.center]
  abel

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
