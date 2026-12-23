import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashGates
import FormalProof4FHE.LWE.GSWOneCircularWeightedRow

/-! # A single hidden row shift in the complete stored-key recovery game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Single
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift)
open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "V" => Fin D → R
local notation "Z" => matrixErrorSampler N M (narrow k)

def trial (v : V) := do
  let H ← $ᵗ HType
  let C ← $ᵗ CType
  let E ← Z
  let s ← $ᵗ Secret k
  check k f s (C * H + E) ((binaryEmbed s ᵥ* C + v) ᵥ* H)

noncomputable def rate (v : V) := Pr[= true | trial k f v].toReal

theorem zero : rate k f 0 = score k f := by
  simp only [rate,score,trial,game,add_zero]

theorem row (i : Fin D) : trial k f (pivot i) = (do
    let H ← $ᵗ HType
    let C ← $ᵗ CType
    let E ← Z
    let s ← $ᵗ Secret k
    check k f s (C * H + E) ((binaryEmbed s ᵥ* C) ᵥ* H + H i)) := by
  simp only [trial,add_vecMul,pivot,single_vecMul,one_smul]
  rfl

theorem same (i : Fin D) (v : V) (hv : IsUnit (v i)) :
    rate k f (pivot i) = rate k f v := by
  let P := change i v
  let U := undo i v
  have hu : P * U = 1 := inverse i v hv
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm CType := {
    toFun := fun C ↦ C * P
    invFun := fun C ↦ C * U
    left_inv := fun C ↦ by simp [Matrix.mul_assoc,hu]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc,hr] }
  let g : Equiv.Perm HType := {
    toFun := fun H ↦ U * H
    invFun := fun H ↦ P * H
    left_inv := fun H ↦ by simp [← Matrix.mul_assoc,hu]
    right_inv := fun H ↦ by simp [← Matrix.mul_assoc,hr] }
  unfold rate
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  unfold trial
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross g g.bijective]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  have ha : v ᵥ* U = pivot i := by
    have h : pivot i ᵥ* P = v := act i v
    rw [← h,vecMul_vecMul,hu,vecMul_one]
  simp only [e,g,Equiv.coe_fn_mk,add_vecMul,vecMul_vecMul,Matrix.mul_assoc,← Matrix.mul_assoc P,hu,
    Matrix.one_mul,← vecMul_vecMul v U,ha]

theorem average : (𝔼 v, rate k f v) = Pr[= true | Hash.independent k f].toReal := by
  have he : evalDist (($ᵗ V) >>= trial k f) = evalDist (Hash.independent k f) := by
    unfold trial Hash.independent
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun H ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun C ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun E ↦ ?_
    rw [evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective (binaryEmbed s ᵥ* C))
      (fun z ↦ check k f s (C * H + E) (z ᵥ* H))
  rw [← probOutput_congr (rfl : true = true) he,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  rfl

theorem bound (i : Fin D) :
    rate k f (pivot i) ≤ 2 * Pr[= true | Hash.independent k f].toReal := by
  have hp (v : V) : 0 ≤ rate k f v := ENNReal.toReal_nonneg
  have he : (𝔼 v, rate k f (v + pivot i)) = Pr[= true | Hash.independent k f].toReal :=
    (Fintype.expect_equiv (Equiv.addRight (pivot i)) _ (rate k f) fun _ ↦ rfl).trans
      (average k f)
  rw [two_mul]
  conv_rhs => lhs; rw [← average]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  refine (Finset.expect_const (Finset.univ_nonempty (α := V)) _).symm.le.trans ?_
  refine Finset.expect_le_expect fun v _ ↦ ?_
  rcases adjacent (v i) (by unfold modulus; exact ⟨_,rfl⟩) with h|h
  · rw [same k f i v h]
    exact le_add_of_nonneg_right (hp _)
  · have ht : IsUnit ((v + pivot i : V) i) := by simpa [pivot] using h
    rw [same k f i _ ht]
    exact le_add_of_nonneg_left (hp _)

variable (F : ∀ j, Guess j) (i : ∀ j, Fin (size j)) {B : Polynomial ℕ}

theorem shifted (hd : Hard size)
    (hf : ∀ j l, Builds (wires j) {fun x ↦ F j x l} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (rate j (F j) (pivot (i j)))) := by
  have hc : negligible (fun j ↦ ENNReal.ofReal (Hash.independentCost j (F j))) :=
    Gates.discharge hd B (fun j ↦ shift (Hash.observe j (F j)))
      (fun j ↦ Gates.independent_mixture j _ (hf j))
  have hi : negligible (fun j ↦ ENNReal.ofReal (Pr[= true | Hash.independent j (F j)].toReal)) := by
    refine negligible_of_le ?_ (negligible_ofReal_add
      (negligible_ofReal_add Hash.small_chance hc) negligible_noise)
    exact fun j ↦ ENNReal.ofReal_le_ofReal (Hash.bound j (F j))
  refine negligible_of_le ?_ (negligible_ofReal_add hi hi)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact bound j _ _

noncomputable def drop (r : Fin D) := rate k f 0 - rate k f (pivot r)

theorem circular_iff (hd : Hard size) :
    Circular ↔ ∀ (P : Polynomial ℕ) (A : ∀ j, Guess j),
      (∀ j l, Builds (wires j) {fun x ↦ A j x l} (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (drop j (A j) (i j))) := by
  have hn := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Tangent.Clique.Direct.Reorder.Block.fits hd
  rw [Lossy.circular_iff hn (fun P A h ↦ Gates.discharge hd P (fun j ↦ Lossy.test j (A j))
    (fun j ↦ Gates.row_mixture j _ (h j)))]
  constructor
  · intro h P A ha
    refine negligible_of_le ?_ (h P A ha)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [drop,zero]
    exact sub_le_self _ ENNReal.toReal_nonneg
  · intro h P A ha
    refine negligible_of_le ?_ (negligible_ofReal_add (h P A ha) (shifted A i hd ha))
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [drop,zero,sub_add_cancel]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Single
