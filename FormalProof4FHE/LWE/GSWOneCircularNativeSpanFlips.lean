import FormalProof4FHE.LWE.GSWOneCircularNativeSpanExceptional

/-! # A sparse change of a full self-message -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

variable {n : ℕ}

def flipAt (s : Bits n) (T : Finset (Fin n)) : Bits n :=
  fun i ↦ if i ∈ T then !s i else s i

theorem flipAt_injective (s : Bits n) : Function.Injective (flipAt s) := by
  intro A B h
  ext i
  have hi := congrFun h i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    cases hs : s i <;> simp_all [flipAt]

theorem choose_lower (n r c : ℕ) (h : (c+1) * r ≤ n) : c^r ≤ n.choose r := by
  have hc : c*r ≤ n+1-r := by rw [add_mul,one_mul] at h; omega
  have ht := (div_le_iff₀ (show 0 < (r.factorial : ℝ) by positivity)).mp
    (Nat.pow_le_choose (α := ℝ) r n)
  have he : (n+1-r)^r ≤ n.choose r * r.factorial := by exact_mod_cast ht
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos r)
  refine le_trans (Nat.mul_le_mul_left (c^r) (Nat.factorial_le_pow r)) ?_
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left hc r).trans he

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

/-- The logarithm is rounded down. Adding one gives sufficient choices. -/
def flipCount := (bits k + k) / Nat.log 2 k + 1

theorem few_flips (b : ℕ) : ∀ᶠ i in atTop, b * flipCount i ≤ bits i + i := by
  filter_upwards [eventually_ge_atTop (2^(2*b)),eventually_ge_atTop (2*b)] with i hi ht
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  have hu := Nat.mul_div_le (bits i + i) (Nat.log 2 i)
  unfold flipCount
  nlinarith only [ht,hu,Nat.mul_le_mul_right ((bits i + i) / Nat.log 2 i) hl,
    Nat.zero_le (bits i)]

theorem enough_flips : ∀ᶠ i in atTop, capacity i ≤ (dimension i).choose (flipCount i) := by
  filter_upwards [eventually_ge_atTop 2,NativeRounds.grows,few_flips 1] with i hi hs ht
  rw [one_mul] at ht
  have hn : (i+1) * flipCount i ≤ dimension i := by
    rw [dim_formula]
    have hg : (i+1)*bits i ≤ (i+1)^5 := by
      change bits i + i + 1 + _ + _ ≤ _ at hs
      nlinarith
    have hh : (i+1)*i ≤ (i+1)^5 := by
      refine le_trans (b := (i+1)^2) (by nlinarith) ?_
      exact Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith only [hh,hg,Nat.mul_le_mul_left (i+1) ht]
  have hl : 0 < Nat.log 2 i := Nat.le_log_of_pow_le (by decide) (by simpa using hi)
  have he : bits i + i < flipCount i * Nat.log 2 i :=
    (Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)
  refine le_trans ?_ (choose_lower _ _ _ hn)
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : i ≠ 0)) (flipCount i))
  rw [← pow_mul,mul_comm (Nat.log 2 i)]
  exact Nat.pow_le_pow_right (by decide) he.le

noncomputable def flipsGap (d : offer) (r : ℕ) :=
  𝔼 s, 𝔼 T ∈ Finset.univ.powersetCard r, |change k d s (flipAt s T)|

theorem flips_le (d : offer) {r : ℕ} (hr : capacity k ≤ Nat.choose N r) :
    ∃ K, Spread k K ∧ flipsGap k d r = weightedGap k d K := by
  let Z := fun s : Ks ↦ (Finset.univ.powersetCard r).image (flipAt s)
  have hz (s : Ks) : capacity k ≤ (Z s).card := by
    unfold Z
    rw [Finset.card_image_of_injective _ (flipAt_injective s),
      Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    exact hr
  refine ⟨_,menu_spread k Z (fun s ↦ .inr (hz s)),?_⟩
  simp only [weightedGap,onSet_sum,flipsGap,Z,Finset.expect_image (flipAt_injective _).injOn]

theorem flips_secure (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) : negligible (fun i ↦ ENNReal.ofReal (flipsGap i (d i) (flipCount i))) := by
  obtain ⟨δ,hδ,he⟩ := weighted_security hl P
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [he,enough_flips] with i hi hf
  obtain ⟨K,hK,h⟩ := flips_le i (d i) hf
  rw [h]
  exact ENNReal.ofReal_le_ofReal (hi _ (hd i) K hK)

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
