import FormalProof4FHE.LWE.GSWOneCircularNativeHintsFamily

/-! # Counts of secret ones in any partition -/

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

local notation "emb" => (binaryEmbed : Bits (dimension k) → (Fin (dimension k) → ZMod (modulus k)))

variable {I : Type} [DecidableEq I] (c : Fin (dimension k) → I)

def bucket (l : I) : Finset (Fin N) := Finset.univ.filter fun i ↦ c i = l

abbrev Profile := ∀ l : I, Fin ((bucket k c l).card + 1)

def profile (s : Ks) : Profile k c := fun l ↦
  ⟨((bucket k c l).filter fun i ↦ s i = true).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

theorem profile_card [Fintype I] : Fintype.card (Profile k c) = ∏ l, ((bucket k c l).card + 1) := by
  simp only [Profile,Fintype.card_pi,Fintype.card_fin]

theorem bucket_iff {l : I} {i : Fin N} : i ∈ bucket k c l ↔ c i = l := by
  simp [bucket]

theorem profile_sum (s : Ks) (l : I) :
    (∑ i ∈ bucket k c l, emb s i) = ↑(profile k c s l).val := by
  simp only [binaryEmbed,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,profile]

theorem diff_sum {s t : Ks} (h : profile k c s = profile k c t) (l : I) :
    ∑ i ∈ bucket k c l, (emb s i - emb t i) = 0 := by
  rw [Finset.sum_sub_distrib,profile_sum,profile_sum,h,sub_self]

theorem swap_profile (t : Ks) (i j : Fin N) (h : c i = c j) :
    profile k c (t ∘ Equiv.swap i j) = profile k c t := by
  funext l
  apply Fin.ext
  dsimp only [profile]
  apply Finset.card_bij (fun x _ ↦ Equiv.swap i j x)
  · intro x hx
    simp only [Finset.mem_filter,bucket_iff,Function.comp_apply] at hx ⊢
    refine ⟨?_,hx.2⟩
    by_cases hi : x = i
    · subst x; rw [Equiv.swap_apply_left,← h,hx.1]
    by_cases hj : x = j
    · subst x; rw [Equiv.swap_apply_right,h,hx.1]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,hx.1]
  · exact fun _ _ _ _ he ↦ (Equiv.swap i j).injective he
  intro x hx
  refine ⟨Equiv.swap i j x,?_,Equiv.swap_apply_self _ _ _⟩
  simp only [Finset.mem_filter,bucket_iff,Function.comp_apply,Equiv.swap_apply_self] at hx ⊢
  refine ⟨?_,hx.2⟩
  by_cases hi : x = i
  · subst x; rw [Equiv.swap_apply_left,← h,hx.1]
  by_cases hj : x = j
  · subst x; rw [Equiv.swap_apply_right,h,hx.1]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,hx.1]

theorem constant_bucket {s t : Ks} (h : profile k c s = profile k c t)
    {l : I} {v : Bool} (ht : ∀ i ∈ bucket k c l, t i = v)
    (i : Fin N) (hi : i ∈ bucket k c l) : s i = t i := by
  have he := congrArg Fin.val (congrFun h l)
  dsimp only [profile] at he
  cases v
  · have h0 : ((bucket k c l).filter (fun j ↦ t j = true)) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr fun j hj ↦ by rw [ht j hj]; decide
    rw [h0,Finset.card_empty,Finset.card_eq_zero] at he
    rw [ht i hi]
    have : i ∉ (bucket k c l).filter (fun j ↦ s j = true) := by rw [he]; simp
    simpa [hi] using this
  have h1 : (bucket k c l).filter (fun j ↦ t j = true) = bucket k c l :=
    Finset.filter_true_of_mem ht
  rw [h1] at he
  have hs := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) he.ge
  rw [ht i hi]
  exact (Finset.mem_filter.mp (hs.symm ▸ hi : i ∈ (bucket k c l).filter (fun j ↦ s j = true))).2

/-! ## Lifting coefficient differences by exchanging bits of one group -/

section

local notation "G" => bucket k c
local notation "hist" => profile k c
local notation "H" => upperPart k (Finset.univ : Finset (Fin N))

variable {X : Type} [AddCommGroup X] [Module (ZMod (modulus k)) X]
def value (B : Fin N → X) (s : Ks) := ∑ i, emb s i • B i

theorem value_sub (B : Fin N → X) (s t : Ks) :
    value k B s - value k B t = ∑ i, (emb s i - emb t i) • B i := by
  simp only [value,sub_smul,Finset.sum_sub_distrib]

theorem swap_value (B : Fin N → X) (t : Ks) {i j : Fin N}
    (hi : t i = false) (hj : t j = true) :
    value k B (t ∘ Equiv.swap i j) - value k B t = B i - B j := by
  have hne : i ≠ j := by rintro rfl; simp [hi] at hj
  have he (z : Fin N) : (emb (t ∘ Equiv.swap i j) z - emb t z) • B z =
      (if z = i then B i else 0) - (if z = j then B j else 0) := by
    by_cases ha : z = i
    · subst z
      simp [binaryEmbed,hi,hj,hne]
    by_cases hb : z = j
    · subst z
      simp [binaryEmbed,hi,hj,hne.symm]
    simp [binaryEmbed,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [value_sub]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The observation of the high part depends affinely on the secret on one
profile. The affine coefficients initially live in the output space. -/
def OnProfile (K : Y →ₗ[R] X) (t : Ks) (B : Fin N → X) :=
  ∀ s, hist s = hist t → K (H s) - K (H t) = value k B s - value k B t

theorem lift_exchange (K : Y →ₗ[R] X) (t : Ks) (B : Fin N → X)
    (h : OnProfile k c K t B) {i j : Fin N} (hc : c i = c j)
    (hi : t i = false) (hj : t j = true) : ∃ y, K y = B i - B j :=
  ⟨H (t ∘ Equiv.swap i j) - H t,by
    rw [map_sub,h _ (swap_profile k c t i j hc),swap_value k B t hi hj]⟩

theorem lift_group (K : Y →ₗ[R] X) (t : Ks) (B : Fin N → X)
    (h : OnProfile k c K t B) (l : I) :
    ∃ z : X, ∀ i ∈ G l, ∃ y : Y, ∀ s, hist s = hist t →
      (emb s i - emb t i) • K y = (emb s i - emb t i) • (B i - z) := by
  by_cases hm : ∃ p ∈ G l, ∃ q ∈ G l, t p = true ∧ t q = false
  · obtain ⟨p,hp,q,hq,htp,htq⟩ := hm
    refine ⟨B p,?_⟩
    intro i hi
    rw [bucket_iff] at hi hp hq
    cases ht : t i with
    | false =>
      obtain ⟨y,hy⟩ := lift_exchange k c K t B h (hi.trans hp.symm) ht htp
      exact ⟨y,fun _ _ ↦ by rw [hy]⟩
    | true =>
      obtain ⟨u,hu⟩ := lift_exchange k c K t B h (hq.trans hp.symm) htq htp
      obtain ⟨v,hv⟩ := lift_exchange k c K t B h (hq.trans hi.symm) htq ht
      exact ⟨u-v,fun _ _ ↦ by rw [map_sub,hu,hv,sub_sub_sub_cancel_left]⟩
  refine ⟨0,?_⟩
  intro i hi
  refine ⟨0,?_⟩
  intro s hs
  have ht (j : Fin N) (hj : j ∈ G l) : t j = t i := by
    cases hi' : t i <;> cases hj' : t j
    · rfl
    · exact (hm ⟨j,hj,i,hi,hj',hi'⟩).elim
    · exact (hm ⟨i,hi,j,hj,hi',hj'⟩).elim
    · rfl
  simp [binaryEmbed,constant_bucket k c hs ht i hi]

theorem common_coefficients [Fintype I] (K : Y →ₗ[R] X) (t : Ks) (B : Fin N → X)
    (h : OnProfile k c K t B) :
    ∃ A : Mask, ∀ s, hist s = hist t →
      K (emb s ᵥ* A - emb t ᵥ* A) = K (H s) - K (H t) := by
  choose z hz using lift_group k c K t B h
  choose y hy using fun i ↦ hz (c i) i ((bucket_iff k c).mpr rfl)
  refine ⟨Matrix.of y,?_⟩
  intro s hs
  have ha : ∑ i, (emb s i - emb t i) • z (c i) = 0 := by
    rw [← Finset.sum_fiberwise Finset.univ c]
    apply Finset.sum_eq_zero
    intro l _
    trans ∑ i ∈ G l, (emb s i - emb t i) • z l
    · apply Finset.sum_congr rfl
      intro i hi
      rw [(bucket_iff k c).mp hi]
    rw [← Finset.sum_smul,diff_sum k c hs,zero_smul]
  rw [← sub_vecMul,vecMul_eq_sum,map_sum,h s hs,value_sub]
  simp only [map_smul,Pi.sub_apply,show ∀ i, Matrix.of y i = y i from fun _ ↦ rfl,
    fun i ↦ hy i s hs,smul_sub,Finset.sum_sub_distrib,
    ha,sub_zero]

theorem lift_profile [Fintype I] (K : Y →ₗ[R] X) (t : Ks) (B : Fin N → X)
    (h : OnProfile k c K t B) :
    ∃ (A : Mask) (b : Y), ∀ s, hist s = hist t →
      K (H s) = K (emb s ᵥ* A + b) := by
  obtain ⟨A,ha⟩ := common_coefficients k c K t B h
  refine ⟨A,H t - emb t ᵥ* A,?_⟩
  intro s hs
  rw [add_sub_left_comm,map_add,ha s hs,add_sub_cancel]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
