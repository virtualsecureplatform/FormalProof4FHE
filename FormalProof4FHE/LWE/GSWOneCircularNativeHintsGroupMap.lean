import FormalProof4FHE.LWE.GSWOneCircularNativeHintsExchanges

/-! # Sums of reference words by center and group -/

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
local notation "emb" => (binaryEmbed : Bits (dimension k) → (Fin (dimension k) → ZMod (modulus k)))

section

variable {I : Type} [DecidableEq I] (c : Fin (dimension k) → I)

local notation "G" => bucket k c
local notation "hist" => profile k c
local notation "allBits" => (Finset.univ : Finset (Fin N))
local notation "H" => upperPart k (Finset.univ : Finset (Fin N))

variable {X : Type} [AddCommGroup X] [Module (ZMod (modulus k)) X]
def Via (K : Y →ₗ[R] X) (d : ViewObserver k) :=
  ∀ (A : Mask) (b v : Y), K b = K v → response k d A b = response k d A v

theorem via_effect (K : Y →ₗ[R] X) (d : ViewObserver k) (hd : Via k K d)
    {b v : Y} (he : K b = K v) : effect k d b = effect k d v := by
  funext A u
  exact hd A _ _ (by rw [map_add,map_add,he])

theorem profile_description [Fintype I] (K : Y →ₗ[R] X) (d : ViewObserver k) (hd : Via k K d)
    (h : ∀ t, ∃ B, OnProfile k c K t B) {b : ℕ}
    (hb : Fintype.card (Profile k c) ≤ 2^b) :
    Described k allBits d b := by
  choose B hB using h
  choose A v ha using fun t ↦ lift_profile k c K t (B t) (hB t)
  refine ⟨Profile k c,inferInstance,hb,hist,
    fun l ↦ A (Function.invFun hist l),fun l ↦ v (Function.invFun hist l),?_⟩
  intro s
  exact via_effect k K d hd (ha _ s Function.apply_invFun_apply.symm)

def aggregate (b : Y) (i : Fin N) (l : I) :=
  ∑ j ∈ G l, if i = j then 0 else b (reference k i j)

def groupMap : Y →ₗ[R] (Y × (Fin N → I → R)) where
  toFun b := (expose k allBits b,aggregate k c b)
  map_add' b v := by
    refine Prod.ext (expose_add k allBits b v) ?_
    funext i l
    change aggregate k c (b+v) i l = aggregate k c b i l + aggregate k c v i l
    rw [aggregate,aggregate,aggregate,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split <;> simp
  map_smul' z b := by
    refine Prod.ext (map_smul (exposed k allBits) z b) ?_
    funext i l
    change aggregate k c (z • b) i l = z * aggregate k c b i l
    rw [aggregate,aggregate,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split <;> simp

def rate (t : Ks) (i : Fin N) (l : I) : R :=
  -stepSize * ((↑(hist t l).val : R) - if c i = l then 1 else 0)

theorem group_signal (s : Ks) (i : Fin N) (l : I) :
    aggregate k c (H s) i l = emb s i * rate k c s i l := by
  have he (j : Fin N) :
      (if i = j then 0 else H s (reference k i j)) =
        -stepSize * emb s i * (emb s j - if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst j
      cases h : s i <;> simp [binaryEmbed,h]
    rw [ite_eq_right hij,ite_eq_right hij,sub_zero,
      ref_product k allBits s (Finset.mem_univ i) (Finset.mem_univ j) hij]
  simp only [aggregate,he,← Finset.mul_sum,Finset.sum_sub_distrib,profile_sum,
    Finset.sum_ite_eq,bucket_iff,rate]
  ring

def groupCoeff (t : Ks) (j : Fin N) : Y × (Fin N → I → R) :=
  (0,Pi.single j (rate k c t j))

theorem group_value (s t : Ks) (hs : hist s = hist t) :
    groupMap k c (H s) = value k (groupCoeff k c t) s := by
  apply Prod.ext
  · simp [groupMap,value,groupCoeff,cancel_upper,Prod.fst_sum]
  funext i l
  change aggregate k c (H s) i l = (∑ j, emb s j • groupCoeff k c t j).2 i l
  rw [group_signal]
  simp [groupCoeff,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,ite_apply,rate,hs]

theorem group_affine (t : Ks) : OnProfile k c (groupMap k c) t (groupCoeff k c t) := by
  intro s hs
  rw [group_value k c s t hs,group_value k c t t rfl]

theorem groups_extra (extra : ℕ) [Fintype I] (d : ViewObserver k) (hd : Via k (groupMap k c) d)
    (hc : (∏ l, ((G l).card + 1)) * 2^(extra + reserve k) ≤ 2^N) :
    DescribedAt k d extra := by
  rw [← profile_card k c] at hc
  have ht : 0 < Fintype.card (Profile k c) := Fintype.card_pos
  have hr : (extra + reserve k) ≤ N := by
    have h : 2^(extra + reserve k) ≤ 2^N := (Nat.le_mul_of_pos_left _ ht).trans hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  refine ⟨allBits,N - (extra + reserve k),?_,profile_description k c _ d hd
    (fun t ↦ ⟨_,group_affine k c t⟩) ?_⟩
  · rw [Finset.card_univ,Fintype.card_fin]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(extra + reserve k) by positivity)
  rw [← pow_add,Nat.sub_add_cancel hr]
  exact hc

theorem groups_described [Fintype I] (d : ViewObserver k) (hd : Via k (groupMap k c) d)
    (hc : (∏ l, ((G l).card + 1)) * 2^reserve k ≤ 2^N) :
    DescribedAt k d := by
  exact groups_extra k c 0 d hd (by simpa only [zero_add] using hc)

theorem groups_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (f : Fin (dimension i) → J),
      (∏ l, ((bucket i f l).card + 1)) * 2^reserve i ≤ 2^dimension i ∧
      Via i (groupMap i f) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply described_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨J,_,_,f,hf,hm⟩ := hi
  exact groups_described i f _ hm hf

end

/-! ## Enough room for all pair sums and arbitrary larger groups -/

section

variable {I : Type} [Fintype I] [DecidableEq I] (c : Fin (dimension k) → I)

local notation "G" => bucket k c

variable {X : Type} [AddCommGroup X] [Module (ZMod (modulus k)) X]
def singletons := (Finset.univ.filter fun l ↦ (G l).card = 1).card

theorem count_price (n : ℕ) :
    (n+1)^5 ≤ 2^(4*n + if n = 1 then 1 else 0) := by
  suffices h : ∀ m : ℕ, (m+2+1)^5 ≤ 2^(4*(m+2)) by
    obtain _|(_|m) := n
    · decide
    · decide
    simpa using h m
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^5 by decide)
    rw [← mul_pow]
    calc
      _ ≤ (3 * (m+2+1))^5 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 3^5 * 2^(4*(m+2)) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ih
      _ ≤ 2^5 * 2^(4*(m.succ+2)) := by
        rw [show 4*(m.succ+2) = 4 + 4*(m+2) by omega,pow_add,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide : 3^5 ≤ 2^5 * 2^4)

theorem group_total : ∑ l, (G l).card = N := by
  have hm : Set.MapsTo c (↑(Finset.univ : Finset (Fin N))) (↑(Finset.univ : Finset I)) :=
    fun _ _ ↦ Finset.mem_univ _
  exact (Finset.card_eq_sum_card_fiberwise hm).symm.trans (by simp)

theorem price_bound :
    (∏ l, ((G l).card + 1))^5 ≤ 2^(4*N + singletons k c) := by
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod (s := Finset.univ) (fun i _ ↦ count_price (G i).card)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    group_total,singletons,Finset.card_filter]

theorem profile_price (r : ℕ) (h : singletons k c + 5 * r ≤ N) :
    (∏ l, ((G l).card + 1)) * 2^r ≤ 2^N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul]
  refine (Nat.mul_le_mul_right _ (price_bound k c)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem profile_fits (h : singletons k c + 5 * reserve k ≤ N) :
    (∏ l, ((G l).card + 1)) * 2^reserve k ≤ 2^N := by
  exact profile_price k c (reserve k) h

theorem room (b : ℕ) : ∀ᶠ i in atTop, b * reserve i ≤ (i+1)^5 := by
  filter_upwards [HelperEntropy.projection_space b] with i hi
  refine le_trans (Nat.mul_le_mul_left b ?_) hi
  unfold reserve
  omega

theorem grouped_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
      (f : Fin (dimension i) → J),
      singletons i f + 5 * reserve i ≤ dimension i ∧ Via i (groupMap i f) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply groups_secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨J,_,_,f,hf,hm⟩ := hi
  exact ⟨J,_,_,f,profile_fits i f hf,hm⟩

def partners (π : Split k) : Fin N → Fin (blockDim k) :=
  fun i ↦ Sum.elim id id (π.symm i)

theorem pair_bucket (π : Split k) (l : Fin (blockDim k)) :
    bucket k (partners k π) l = {π (.inl l),π (.inr l)} := by
  ext i
  obtain ⟨x,rfl⟩ := π.surjective i
  cases x <;> simp [bucket_iff,partners]

theorem paired_secure (hl : Hard dimension) (P : Polynomial ℕ) (π : ∀ i, Split i)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Via i (groupMap i (partners i (π i))) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply grouped_secure hl P d hd
  filter_upwards [h,room 5] with i hi hr
  refine ⟨_,inferInstance,inferInstance,partners i (π i),?_,hi⟩
  have hs : singletons i (partners i (π i)) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro l _
    simp [pair_bucket]
  rw [hs,dim_formula]
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
