import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyStored

/-! # Security when the short image is independent of the stored signal -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)

section

open LeftoverHash (binarySubsetSum)
open Mini.Remix.Roll.Wet.Public
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
theorem subset_eq {q d n : ℕ} (A : Fin n → Fin d → ZMod q) (s : Bits n) :
    binarySubsetSum A s = binaryEmbed s ᵥ* Matrix.of A := by
  funext j
  simp only [binarySubsetSum,Finset.sum_apply,ite_apply,Pi.zero_apply,binaryEmbed,vecMul,
    dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul]

noncomputable def imageLoss (j : ℕ) :=
  bitLoss (dimension j) (modulus (atRoot j)^dimension (atRoot j))

theorem independent_le (hk : atRoot k ≤ k) (F : Observation k → Bool) :
    (𝔼 C : Projection k, 𝔼 z, cell k hk F C z) ≤ model k hk (fun _ ↦ F) + imageLoss k := by
  let G := fun (A : Fin N → Image k) (z : Image k) ↦ cell k hk F (Matrix.of A) z
  have hg (A z) : |G A z| ≤ 5 := by
    obtain ⟨hn,ht⟩ := cell_range k hk F (Matrix.of A) z
    rw [abs_of_nonneg hn]
    exact ht.trans (by norm_num)
  have ht := hash_le G hg
  simp only [G,subset_eq,Image,Fintype.card_fun,Fintype.card_fin,ZMod.card] at ht
  rw [model_eq]
  unfold imageLoss
  refine le_trans (le_of_eq ?_) (ht.trans_eq (congrArg (· + _) ?_))
  · exact (Fintype.expect_equiv Matrix.of _ _ (fun _ ↦ rfl)).symm
  · exact Fintype.expect_equiv Matrix.of _ _ (fun _ ↦ rfl)

theorem image_small : negligible (fun i ↦ ENNReal.ofReal (imageLoss i)) := by
  refine negligible_of_le ?_ coupling_small
  intro i
  apply ENNReal.ofReal_le_ofReal
  have hd : Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle.sideDim i
      ≤ dimension i := by rw [Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle.side_size]; omega
  unfold imageLoss couplingLoss bitLoss
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
  gcongr
  norm_num

noncomputable def independent (f : Guess k) :=
  if hk : atRoot k ≤ k then
    𝔼 s, 𝔼 C : Projection k, 𝔼 z, cell k hk (recover k f s) C z
  else 0

theorem independent_secure (hl : Hard dimension) (B : Polynomial ℕ) (f : ∀ j, Guess j)
    (hf : ∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (independent j (f j))) := by
  obtain ⟨ε,hε,he⟩ := public_model hl (recoverCost B)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add Affine.Lossy.Hash.small_chance hε) image_small)
  filter_upwards [he,smaller] with j hj hk
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    (independent_le j hk (recover j (f j) s)).trans
      (add_le_add (hj hk _ (recover_gates j (f j) (hf j) s)) le_rfl)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,chance_eq] at ht
  rw [independent,dite_eq_left hk]
  exact ENNReal.ofReal_le_ofReal ht

end

/-! ## A fixed hidden row suffices in the projected experiment -/

section

open Triangle.FreeMask.Extract.Row (pivot change undo act inverse adjacent)
noncomputable def offset (F : Test k) (v : Image k) :=
  if hk : atRoot k ≤ k then
    𝔼 s, 𝔼 C : Projection k, cell k hk (F s) C (binaryEmbed s ᵥ* C + v)
  else 0

theorem offset_zero (f : Guess k) :
    offset k (recover k f) 0 = compressedRecovery k f := by
  unfold offset compressedRecovery
  split
  · simp only [model_eq,add_zero]
    rw [Finset.expect_comm]
  rfl

theorem offset_nonneg (F : Test k) (v : Image k) : 0 ≤ offset k F v := by
  unfold offset
  split
  · exact Finset.le_expect Finset.univ_nonempty (fun _ _ ↦
      Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (cell_range _ _ _ _ _).1))
  exact le_rfl

theorem offset_same (F : Test k) (i : Fin D) (v : Image k) (hv : IsUnit (v i)) :
    offset k F (pivot i) = offset k F v := by
  let P := change i v
  let T := undo i v
  have hu : P * T = 1 := inverse i v hv
  have hr : T * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm (Projection k) := {
    toFun := fun C ↦ C * P
    invFun := fun C ↦ C * T
    left_inv := fun C ↦ by simp [Matrix.mul_assoc,hu]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc,hr] }
  let g : Equiv.Perm (Base k) := {
    toFun := fun H ↦ T * H
    invFun := fun H ↦ P * H
    left_inv := fun H ↦ by simp [← Matrix.mul_assoc,hu]
    right_inv := fun H ↦ by simp [← Matrix.mul_assoc,hr] }
  have ha : v ᵥ* T = pivot i := by
    have h : pivot i ᵥ* P = v := act i v
    rw [← h,vecMul_vecMul,hu,vecMul_one]
  unfold offset
  split
  · apply Finset.expect_congr rfl
    intro s _
    apply Fintype.expect_equiv e
    intro C
    unfold cell
    apply Finset.expect_congr rfl
    intro c _
    apply Finset.expect_congr rfl
    intro b _
    apply Fintype.expect_equiv g
    intro H
    simp only [e,g,Equiv.coe_fn_mk,compressed,add_vecMul,vecMul_vecMul,Matrix.mul_assoc,
      ← Matrix.mul_assoc P,hu,Matrix.one_mul,← vecMul_vecMul v T,ha]
  rfl

theorem offset_average (f : Guess k) :
    (𝔼 v, offset k (recover k f) v) = independent k f := by
  unfold offset independent
  by_cases hk : atRoot k ≤ k
  · simp only [dite_eq_left hk]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro s _
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro C _
    exact Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* C)) _ _ fun _ ↦ rfl
  simp only [dite_eq_right hk,Finset.expect_const Finset.univ_nonempty]

theorem offset_bound (f : Guess k) (i : Fin D) :
    offset k (recover k f) (pivot i) ≤ 2 * independent k f := by
  let F := recover k f
  have he : (𝔼 v, offset k F (v + pivot i)) = independent k f :=
    (Fintype.expect_equiv (Equiv.addRight (pivot i)) _ (offset k F) fun _ ↦ rfl).trans
      (offset_average k f)
  rw [two_mul]
  conv_rhs => lhs; rw [← offset_average]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  refine (Finset.expect_const (Finset.univ_nonempty (α := Image k)) _).symm.le.trans ?_
  refine Finset.expect_le_expect fun v _ ↦ ?_
  rcases adjacent (v i) (by unfold modulus; exact ⟨_,rfl⟩) with h|h
  · rw [offset_same k _ i v h]
    exact le_add_of_nonneg_right (offset_nonneg _ _ _)
  · have ht : IsUnit ((v + pivot i : Image k) i) := by simpa [pivot] using h
    rw [offset_same k _ i _ ht]
    exact le_add_of_nonneg_left (offset_nonneg _ _ _)

variable (i : ∀ j, Fin (dimension (atRoot j)))

theorem shifted_secure (hl : Hard dimension) (B : Polynomial ℕ) (f : ∀ j, Guess j)
    (hf : ∀ j a, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x a} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (offset j (recover j (f j)) (pivot (i j)))) := by
  have he := independent_secure hl B f hf
  refine negligible_of_le ?_ (negligible_ofReal_add he he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact offset_bound j _ _

noncomputable def drop (f : Guess k) (a : Fin D) :=
  offset k (recover k f) 0 - offset k (recover k f) (pivot a)

/-- The only comparison left by this reduction is between zero and
one standard basis vector in the short projection. -/
theorem circular_iff_drop (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
      (∀ j a, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x a} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (drop j (f j) (i j))) := by
  rw [circular_iff_compressed hl]
  constructor
  · intro h B f hf
    refine negligible_of_le ?_ (h B f hf)
    intro j
    apply ENNReal.ofReal_le_ofReal
    rw [drop,offset_zero]
    exact sub_le_self _ (offset_nonneg _ _ _)
  intro h B f hf
  refine negligible_of_le ?_ (negligible_ofReal_add (h B f hf) (shifted_secure i hl B f hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [drop,offset_zero,sub_add_cancel]

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
