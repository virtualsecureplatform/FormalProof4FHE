import FormalProof4FHE.LWE.GSWOneCircularNativeHintsMeasurements

/-! # An affine formula leaving only products of differences -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy

open BoundedMoment StoredParity.Circuit
open Mini.Remix (atRoot)
open GSWStoredSecurityView
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank gadgetBlock)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "vec" => Fin (dimension k) → ZMod (modulus k)
local notation "emb" => (binaryEmbed : Bits (dimension k) → (Fin (dimension k) → ZMod (modulus k)))

/-- Vary one bit of the chosen representative, with the other bits held fixed. -/
def gradient (T : Finset (Fin N)) (t : Ks) : Mask := Matrix.of fun i ↦
  upperPart k T (Function.update t i true) - upperPart k T (Function.update t i false)

def approximate (T : Finset (Fin N)) (t s : Ks) : Y :=
  emb s ᵥ* gradient k T t + -upperPart k T t

theorem ref_product (T : Finset (Fin N)) (s : Ks) {i j : Fin N} (hi : i ∈ T)
    (hj : j ∈ T) (hne : i ≠ j) :
    upperPart k T s (reference k i j) = -stepSize * emb s i * emb s j := by
  rw [reference_eq k T s i j hi hj hne]
  cases hs : s i <;> cases ht : s j <;> simp [binaryEmbed,hs,ht]

theorem ref_gradient (T : Finset (Fin N)) (t : Ks) {i j : Fin N} (hi : i ∈ T)
    (hj : j ∈ T) (hne : i ≠ j) (a : Fin N) :
    gradient k T t a (reference k i j) =
      (if a = i then -stepSize * emb t j else 0) +
      (if a = j then -stepSize * emb t i else 0) := by
  change upperPart k T (Function.update t a true) (reference k i j) -
    upperPart k T (Function.update t a false) (reference k i j) = _
  rw [ref_product k T _ hi hj hne,ref_product k T _ hi hj hne]
  by_cases ha : a = i
  · subst a
    simp [binaryEmbed,hne,hne.symm]
  by_cases hb : a = j
  · subst a
    simp [binaryEmbed,hne,hne.symm]
  simp [binaryEmbed,ha,hb,Ne.symm ha,Ne.symm hb]

theorem ref_linear (T : Finset (Fin N)) (t s : Ks) {i j : Fin N} (hi : i ∈ T)
    (hj : j ∈ T) (hne : i ≠ j) :
    (emb s ᵥ* gradient k T t) (reference k i j) =
      emb s i * (-stepSize * emb t j) + emb s j * (-stepSize * emb t i) := by
  simp only [vecMul,dotProduct,ref_gradient k T t hi hj hne,mul_add,mul_ite,mul_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem ref_difference (T : Finset (Fin N)) (t s : Ks) {i j : Fin N} (hi : i ∈ T)
    (hj : j ∈ T) (hne : i ≠ j) :
    upperPart k T s (reference k i j) - approximate k T t s (reference k i j) =
      -stepSize * (emb s i - emb t i) * (emb s j - emb t j) := by
  rw [approximate,Pi.add_apply,Pi.neg_apply,ref_linear k T _ _ hi hj hne,
    ref_product k T _ hi hj hne,ref_product k T _ hi hj hne]
  ring

theorem expose_approximate (T : Finset (Fin N)) (t s : Ks) :
    expose k T (approximate k T t s) = 0 := by
  have he (u : Ks) : exposed k T (upperPart k T u) = 0 := cancel_upper k T u
  change exposed k T (approximate k T t s) = 0
  rw [approximate,vecMul_eq_sum,map_add,map_neg,he,neg_zero,add_zero,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  change emb s i • exposed k T (upperPart k T (Function.update t i true) -
    upperPart k T (Function.update t i false)) = 0
  rw [map_sub,he,he,sub_self,smul_zero]

/-! ## Whole families of row measurements determined by a single hint -/

section

variable {L : Type}
def rowSum (T : Finset (Fin N)) (i : Fin N) (u : vec) (b : Y) : R :=
  ∑ j ∈ T, u j * b (reference k i j)

def moment (T : Finset (Fin N)) (u : vec) (s : Ks) : R :=
  stepSize * ∑ j ∈ T, u j * emb s j

/-- This weight has the same scaled moment on any two secrets with the same hint. -/
def Known (T : Finset (Fin N)) (a : Ks → L) (u : vec) :=
  ∀ s t, a s = a t → moment k T u s = moment k T u t

def ReadsRows (T : Finset (Fin N)) (a : Ks → L) (d : ViewObserver k) :=
  ∀ (A : Mask) (b c : Y), expose k T b = expose k T c →
    (∀ i ∈ T, ∀ u : vec, u i = 0 → Known k T a u → rowSum k T i u b = rowSum k T i u c) →
      response k d A b = response k d A c

theorem row_add (T : Finset (Fin N)) (i : Fin N) (u : vec) (b c : Y) :
    rowSum k T i u (b+c) = rowSum k T i u b + rowSum k T i u c := by
  simp only [rowSum,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem row_difference (T : Finset (Fin N)) {i : Fin N} (hi : i ∈ T)
    (u : vec) (hu : u i = 0) (t s : Ks) :
    rowSum k T i u (upperPart k T s) - rowSum k T i u (approximate k T t s) =
      -(emb s i - emb t i) * (moment k T u s - moment k T u t) := by
  unfold rowSum moment
  rw [← Finset.sum_sub_distrib,← mul_sub,← Finset.sum_sub_distrib,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases he : i = j
  · subst j
    simp [hu]
  rw [← mul_sub,ref_difference k T t s hi hj he]
  ring

theorem rows_effect (T : Finset (Fin N)) (a : Ks → L) (d : ViewObserver k)
    (hd : ReadsRows k T a d) (s t : Ks) (ha : a s = a t) :
    effect k d (upperPart k T s) = effect k d (approximate k T t s) := by
  funext A b
  apply hd A
  · rw [expose_add,expose_add,cancel_upper,expose_approximate]
  intro i hi u hu hk
  rw [row_add,row_add]
  apply congrArg (_ + ·)
  apply sub_eq_zero.mp
  rw [row_difference k T hi u hu,hk s t ha,sub_self,mul_zero]

theorem described_rows [Fintype L] (T : Finset (Fin N)) (a : Ks → L)
    (d : ViewObserver k) (hd : ReadsRows k T a d)
    {b : ℕ} (hb : Fintype.card L ≤ 2^b) : Described k T d b := by
  refine ⟨L,inferInstance,hb,a,fun l ↦ gradient k T (Function.invFun a l),
    fun l ↦ -upperPart k T (Function.invFun a l),?_⟩
  intro s
  exact rows_effect k T a d hd s _ Function.apply_invFun_apply.symm

theorem rows_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (b : ℕ),
      reserve i + b ≤ T.card ∧ ∃ (I : Type) (_ : Fintype I) (a : Bits (dimension i) → I),
        Fintype.card I ≤ 2^b ∧ ReadsRows i T a (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply described_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨T,b,ht,I,hi,a,hc,ha⟩ := hi
  exact ⟨T,b,ht,described_rows i T a _ ha hc⟩

end

/-! ## Many row sums from a shared family of weights -/

section

variable {p : ℕ}
def moments (T : Finset (Fin N)) (U : Fin p → vec) (s : Ks) :
    Fin p → Fin (2^highCount k) :=
  fun i ↦ short k (∑ j ∈ T, U i j * emb s j)

theorem moments_known (T : Finset (Fin N)) (U : Fin p → vec) (i : Fin p) :
    Known k T (moments k T U) (U i) := by
  intro s t h
  unfold moment
  exact (short_scaled k _).trans ((congrArg (fun z : Fin (2^highCount k) ↦
      stepSize * (z.val : R)) (congrFun h i)).trans (short_scaled k _).symm)

def mix (U : Fin p → vec) (z : Fin p → R) : vec := fun j ↦ ∑ i, z i * U i j

theorem moment_mix (T : Finset (Fin N)) (U : Fin p → vec) (z : Fin p → R) (s : Ks) :
    moment k T (mix k U z) s = ∑ i, z i * moment k T (U i) s := by
  simp only [mix,moment,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum,mul_assoc,mul_left_comm (z i) stepSize]

theorem mix_known {L : Type} (T : Finset (Fin N)) (a : Ks → L) (U : Fin p → vec)
    (h : ∀ i, Known k T a (U i)) (z : Fin p → R) :
    Known k T a (mix k U z) := by
  intro s t ht
  rw [moment_mix,moment_mix]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (z i * ·) (h i s t ht)

/-- All centers and all combinations of the same p weight vectors are
available together. At center i the combination must vanish at i. -/
def ReadsFamily (T : Finset (Fin N)) (U : Fin p → vec) (d : ViewObserver k) :=
  ∀ (A : Mask) (b c : Y), expose k T b = expose k T c →
    (∀ i ∈ T, ∀ z : Fin p → R, mix k U z i = 0 →
      rowSum k T i (mix k U z) b = rowSum k T i (mix k U z) c) →
      response k d A b = response k d A c

theorem reads_rows_of_known {L : Type} (T : Finset (Fin N)) (a : Ks → L)
    (U : Fin p → vec) (h : ∀ i, Known k T a (U i)) (d : ViewObserver k)
    (hd : ReadsFamily k T U d) : ReadsRows k T a d := by
  intro A b c he hr
  exact hd A b c he fun i hi z hz ↦ hr i hi _ hz (mix_known k T a U h z)

theorem family_description (T : Finset (Fin N)) (U : Fin p → vec) (d : ViewObserver k)
    (hd : ReadsFamily k T U d) : Described k T d (highCount k * p) := by
  refine described_rows k T (moments k T U) d
    (reads_rows_of_known k T _ U (moments_known k T U) d hd) ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul]

theorem family_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (t : ℕ)
      (U : Fin t → Fin (dimension i) → ZMod (modulus i)),
        reserve i + highCount i * t ≤ T.card ∧ ReadsFamily i T U (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply described_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨T,t,U,ht,hU⟩ := hi
  exact ⟨T,_,ht,family_description i T U _ hU⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
