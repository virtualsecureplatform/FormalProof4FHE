import FormalProof4FHE.LWE.GSWOneCircularHintWordsTransfer

/-! # Free affine observations and quartic adaptive measurements -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintWords
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank difference)
open NativeHints (observeBody)
open RowShiftRank (phase)
open NativeAux (decision compressedView)
open AdaptiveWords (read Within)
open AdditiveColumns (change)
open Sketch (adaptive Tree)
open Sketch.Noisy (depth)

/-! ## A free first observation under binary-secret LWE -/

section

open NativeAux (afterAffine)
open NativeHints (actualGap actual_le)
local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (δ : ℕ → ℝ) (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hs : ∀ᶠ i in atTop, Selected i (afterAffine i (D i)) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (actualGap i (D i))) := by
  obtain ⟨ε,hε,he⟩ := compare hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε hδ)
  filter_upwards [he,hs] with i hi ht
  exact ENNReal.ofReal_le_ofReal (hi _ _ (hd i) ht)

theorem absolute (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P)
    (ht : ∀ᶠ i in atTop, ∀ y, Within i (budget i) (afterAffine i (D i) y)) :
    negligible (fun i ↦ ENNReal.ofReal (actualGap i (D i))) := by
  refine secure hl P D hd _ DiscreteGaussianTail.half_pow_negligible ?_
  filter_upwards [ht,HintProfile.space,eventually_ge_atTop 1] with i hi hn hk
  exact of_budget i hk (by omega) _ hi

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P)
    (ht : ∀ᶠ i in atTop, ∀ y, Within i (budget i) (afterAffine i (D i) y)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (actual_le i _)) (absolute hl P D hd ht)

end

/-! ## Retaining the full quartic depth after one same-key observation -/

section

theorem projection : ∀ᶠ i in atTop, NativeAux.bits i + 2*i+1 ≤ (i+1)^4 := by
  filter_upwards [Mini.Remix.grows.eventually (eventually_ge_atTop (4*36^4)),
    eventually_ge_atTop 1] with i hi hk
  change 4*36^4 ≤ atRoot i at hi
  have hx : 4 * (atRoot i + 1)^7 ≤ (i+1)^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 36^4)
    calc
      _ = (4 * 36^4) * (atRoot i + 1)^7 := by ring
      _ ≤ (atRoot i+1) * (atRoot i+1)^7 := by gcongr; omega
      _ = ((atRoot i+1)^2)^4 := by ring
      _ ≤ (36*(i+1))^4 := Nat.pow_le_pow_left (HelperEntropy.root_upper i) _
      _ = _ := by rw [mul_pow]
  have hy : 2*(2*i+1) ≤ (i+1)^4 := by
    have hh : 2*i+1 ≤ (i+1)^2 := by nlinarith
    calc
      _ ≤ (i+1)^2 * (i+1)^2 := Nat.mul_le_mul (by nlinarith) hh
      _ = _ := by ring
  have he : NativeAux.bits i = 2 * (atRoot i+1)^7 := by
    unfold NativeAux.bits width scale
    rw [dim_formula]
    ring
  rw [he]
  omega

theorem room : ∀ᶠ i in atTop, (i + scale i)*Sketch.Noisy.depth i + 1 ≤ budget i := by
  filter_upwards [projection] with i hi
  rw [budget,dim_formula]
  unfold Sketch.Noisy.depth scale
  have h : (i+(i+1))*(i+1)^4 + (i+1)^4 = 2*(i+1)^5 := by ring
  omega

end

/-! ## Query libraries chosen using all public, linear and diagonal columns -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

def Quartic (D : offer) : Prop :=
  ∃ (d : ℕ) (I₀ C : Type) (_ : Fintype I₀) (_ : Fintype C)
    (L : I₀ → Y →+ ZMod (modulus k)) (coins : ProbComp C)
    (U : Mask → C → Tree I₀ (ZMod (modulus k)) d),
    Fintype.card I₀ ≤ 2^k ∧ d ≤ Sketch.Noisy.depth k ∧
      adaptive (native k) pub D L coins U

theorem quartic (hr : (k + scale k)*Sketch.Noisy.depth k + 1 ≤ budget k)
    (D : offer) (ht : Quartic k D) : Within k (budget k) D := by
  obtain ⟨d,I₀,C,hi,hc,L,p,U,hL,hd,h⟩ := ht
  exact AdaptiveWords.of_tree k D L p U h k hL
    ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) 1).trans hr)

end

section

open NativeAux (afterAffine)
open NativeHints (actualGap actual_le)
local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem adaptive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (ht : ∀ᶠ i in atTop, ∀ y, Quartic i (afterAffine i (D i) y)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original hl P D hd
  filter_upwards [ht,room] with i hi hr
  exact fun y ↦ quartic i hr _ (hi y)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintWords
