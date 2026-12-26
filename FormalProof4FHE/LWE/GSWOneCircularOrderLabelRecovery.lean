import FormalProof4FHE.LWE.GSWOneCircularOrderLabelMarkers

/-! # Restoring the ordered arrays and bounding word ties -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (Chart rotated move reorder act localGap fill build test Ready penalty)

/-! ## Exact recovery including ties -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Obs" => HelperEntropy.Observation k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
open SecretCube (release tags piece)

theorem swap_marker (X Y : Obs) (a : Fin u) (t b : Bool)
    (h : SecretCube.index k L X a t = SecretCube.index k L Y a b) :
    markAt k L X.1 a t = markAt k L Y.1 a b := by
  have hh : piece k L X a t = piece k L Y a b := SecretCube.number_injective k h
  have hz := congrFun (congrFun hh 0) (column k)
  simpa only [markAt,piece,RowSwap.row,ite_eq_left (is_control k)] using
    congrArg ZMod.val hz

theorem complete (X Y : Obs) (hr : release k L X = release k L Y)
    (ho : order k L X = order k L Y) : X = Y := by
  refine SecretCube.complete k L X Y hr ?_
  funext a
  have he := congrFun (Prod.mk.inj hr).2 a
  have ht := congrFun ho a
  simp only [WordSwap.values,Prod.mk.injEq] at he
  have hs : (SecretCube.index k L X a false = SecretCube.index k L Y a false ∧
      SecretCube.index k L X a true = SecretCube.index k L Y a true) ∨
      (SecretCube.index k L X a false = SecretCube.index k L Y a true ∧
      SecretCube.index k L X a true = SecretCube.index k L Y a false) := by omega
  rcases hs with h | h
  · simp only [SecretCube.tags,h.1,h.2]
  have h₁ := swap_marker k L X Y a _ _ h.1
  have h₂ := swap_marker k L X Y a _ _ h.2
  by_cases hx : markAt k L Y.1 a false = markAt k L Y.1 a true
  · simpa only [order,h₁,h₂,hx,ite_true] using ht
  simp only [order,h₁,h₂,ite_eq_right hx,ite_eq_right (Ne.symm hx),decide_eq_decide] at ht
  omega

end

/-! ## The cost of a tie between the leading words -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Q" => ZMod q

theorem equality (i t : Fin n) (j : Fin m) (hi : i ≠ t) :
    (𝔼 A : Mask, if A i j = A t j then (1:ℝ) else 0) = (1:ℝ) / q := by
  let f := fun A : Mask ↦ if A i j = A t j then (1:ℝ) else 0
  let g := fun (A : Mask) (z : Q) ↦ if A i j + z = A t j then (1:ℝ) else 0
  have he (z : Q) : (𝔼 A, g A z) = 𝔼 A, f A := by
    let M : Mask := fun a _ ↦ if a = i then z else 0
    refine Fintype.expect_equiv (Equiv.addRight M) _ _ fun A ↦ ?_
    change g A z = if A i j + M i j = A t j + M t j then (1:ℝ) else 0
    simp [g,M,Ne.symm hi]
  have hv (A : Mask) : (𝔼 z, g A z) = (1:ℝ) / q := by
    have hh (z : Q) : A i j + z = A t j ↔ z = A t j - A i j := by
      rw [add_comm,eq_sub_iff_add_eq]
    simp [g,hh,ZMod.card]
  have ht := Finset.expect_comm Finset.univ Finset.univ g
  simpa only [he,hv,Finset.expect_const Finset.univ_nonempty] using ht.symm

end

section

variable (k : ℕ) {u l : ℕ}
local notation "q" => modulus k
local notation "Mask" => PlantedMasks.Mask k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
noncomputable def toll (A : Mask) : ℝ :=
  ∑ i : Fin u, if markAt k L A i false = markAt k L A i true then 1 else 0

theorem toll_nn (A : Mask) : 0 ≤ toll k L A := by
  unfold toll
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num

theorem toll_one (A : Mask) (h : ¬Clear k L A) : 1 ≤ toll k L A := by
  unfold Clear at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  unfold toll
  exact le_trans (by simp [ha] : (1:ℝ) ≤
      if markAt k L A a false = markAt k L A a true then 1 else 0)
    (Finset.single_le_sum (f := fun i ↦
      if markAt k L A i false = markAt k L A i true then (1:ℝ) else 0)
      (fun _ _ ↦ by split <;> norm_num) (Finset.mem_univ a))

theorem toll_mean : (𝔼 A, toll k L A) = u * ((1:ℝ)/q) := by
  have he (a : Fin u) :
      (𝔼 A, if markAt k L A a false = markAt k L A a true then (1:ℝ) else 0) = (1:ℝ)/q := by
    have hh : L (a,0,false) ≠ L (a,0,true) := L.injective.ne (by simp)
    simpa only [markAt,(ZMod.val_injective q).eq_iff] using @equality _ _ q _ _ _ (column k) hh
  simp only [toll,Finset.expect_sum_comm,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
