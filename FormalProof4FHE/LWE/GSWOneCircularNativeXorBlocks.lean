import FormalProof4FHE.LWE.GSWOneCircularNativeXorTable

/-! # Parity layouts that retain a top response in every large block -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeXor
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

/-! ## Enough free coordinates in quadratically many groups -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (observeBody reserve)
variable (k : ℕ)
local notation "N" => dimension k
local notation "J" => atRoot k
local notation "κ" => (k+1)

variable {b d : ℕ} (ι : Layout (dimension k) b d)

open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-- The number of groups, and the number of free coordinates per group. -/
def groups := 524288 * κ^2
def free := κ * Nat.sqrt k / 1024

theorem upper (hk : 900 ≤ k) : reserve k ≤ 400 * κ^3 * Nat.sqrt k := by
  have hs : 30 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have hm : 10*(J+1) ≤ 21*Nat.sqrt k := by unfold atRoot; omega
  have hb : (Nat.sqrt k)^2 ≤ κ := by rw [sq]; exact (Nat.sqrt_le k).trans (Nat.le_succ k)
  have hc : 10^7 * (J+1)^7 ≤ 21^7 * (κ^3 * Nat.sqrt k) := by
    calc
      _ = (10*(J+1))^7 := by rw [mul_pow]
      _ ≤ (21*Nat.sqrt k)^7 := Nat.pow_le_pow_left hm 7
      _ = 21^7 * (((Nat.sqrt k)^2)^3 * Nat.sqrt k) := by ring
      _ ≤ _ := by gcongr
  have ht : κ ≤ κ^3 * Nat.sqrt k := by
    calc
      _ ≤ κ^3 := Nat.le_self_pow (by decide) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  unfold reserve
  rw [size_eq]
  change (J+1)^2 * (2 * (J+1)^5) + k + 1 ≤ _
  rw [show (J+1)^2 * (2 * (J+1)^5) = 2 * (J+1)^7 by ring, mul_assoc 400]
  omega

theorem enough (hk : 900 ≤ k) : reserve k ≤ groups k * free k := by
  have hs : 30 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have ha : 901 * 30 ≤ κ * Nat.sqrt k := Nat.mul_le_mul (by omega) hs
  have hx : 400 * (κ * Nat.sqrt k) ≤ 524288 * free k := by unfold free; omega
  refine (upper k hk).trans ?_
  calc
    _ = κ^2 * (400 * (κ * Nat.sqrt k)) := by ring
    _ ≤ κ^2 * (524288 * free k) := Nat.mul_le_mul_left _ hx
    _ = _ := by unfold groups; ring

theorem room (hk : 900 ≤ k) : groups k * (free k + 1)^2 ≤ N := by
  have hs : 30 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have ha : 901 * 30 ≤ κ * Nat.sqrt k := Nat.mul_le_mul (by omega) hs
  have hx : 512 * (free k + 1) ≤ κ * Nat.sqrt k := by unfold free; omega
  have hb : (Nat.sqrt k)^2 ≤ κ := by rw [sq]; exact (Nat.sqrt_le k).trans (Nat.le_succ k)
  rw [size_eq]
  calc
    _ = 2 * κ^2 * (512 * (free k + 1))^2 := by unfold groups; ring
    _ ≤ 2 * κ^2 * (κ * Nat.sqrt k)^2 := by gcongr
    _ = 2 * κ^4 * (Nat.sqrt k)^2 := by ring
    _ ≤ 2 * κ^4 * κ := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem layouts (hk : 900 ≤ k) : Nonempty (Layout N (groups k) (free k)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [sq] using room k hk

theorem smaller (c : ℕ) : ∀ᶠ i in atTop, c * groups i < dimension (atRoot i) := by
  filter_upwards [eventually_ge_atTop ((c*524288+1)^2)] with i hi
  have hu : c*524288+1 ≤ Nat.sqrt i := Nat.le_sqrt.mpr (by rwa [← sq])
  have hv : i+1 ≤ (atRoot i + 1)^2 := by
    have h := Nat.lt_succ_sqrt i
    unfold atRoot
    nlinarith
  rw [size_eq]
  calc
    c * groups i = (c*524288)*(i+1)^2 := by unfold groups; ring
    _ < (atRoot i+1)*(i+1)^2 := by gcongr; unfold atRoot; omega
    _ ≤ (atRoot i+1)*((atRoot i+1)^2)^2 := by gcongr
    _ = (atRoot i+1)^5 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end

/-! ## A retained top response in every large block -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeHints (observeBody reserve)
variable (k : ℕ)
local notation "N" => dimension k

variable {b d : ℕ} (ι : Layout (dimension k) b d)

theorem pair_in (hk : 1 ≤ k) (hb : 1 ≤ b) (T : Finset (Fin N)) (h : b < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ Keep k ι (levelRow k (i,j.succ) (top k)) := by
  by_cases ht : ∀ j ∈ T, j ∈ Set.range ι
  · have hx : ∀ j : T, ∃ u, ι u = j.val := fun j ↦ ht j.val j.property
    choose a ha using hx
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ (a j).1)
      (by simpa using h)
    refine ⟨i.val,i.property,j.val,j.property,fun e ↦ hij (Subtype.ext e),?_⟩
    apply keep_top k ι hk
    refine ⟨(a i).1, (a i).2.1, (a i).2.2, (a j).2.1, (a j).2.2, (ha i).symm,?_⟩
    rw [he]
    exact (ha j).symm
  push Not at ht
  obtain ⟨i,hi,hi'⟩ := ht
  obtain ⟨j,hj,hij⟩ := Finset.exists_mem_ne (hb.trans_lt h) i
  exact ⟨i,hi,j,hj,hij.symm,keep_exterior k ι i j _ (.inl hi')⟩

theorem dense_top (c : ℕ) :
    ∀ᶠ i in atTop, ∃ (b d : ℕ) (ι : Layout (dimension i) b d),
      reserve i ≤ b*d ∧ c*b < dimension (atRoot i) ∧
      ∀ T : Finset (Fin (dimension i)), b < T.card →
        ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ Keep i ι (levelRow i (u,v.succ) (top i)) := by
  filter_upwards [smaller c,eventually_ge_atTop 900] with i hi hk
  obtain ⟨e⟩ := layouts i hk
  refine ⟨_,_,e,enough i hk,hi,pair_in i e (by omega) ?_⟩
  unfold groups
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P)
    (h : ∀ᶠ i in atTop, ∃ ι : Layout (dimension i) (groups i) (free i), Reads i ι (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf
  filter_upwards [h,eventually_ge_atTop 900] with i hi hk
  obtain ⟨e,he⟩ := hi
  exact ⟨_,_,e,enough i hk,he⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeXor
