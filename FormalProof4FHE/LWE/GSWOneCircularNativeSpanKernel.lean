import FormalProof4FHE.LWE.GSWOneCircularNativeSpanGap

/-! # Controlling secret-dependent linear combinations of columns -/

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

noncomputable def mass {I : Type} [Fintype I] (K : I → I → ℝ) :=
  ∑ i, ∑ j, K i j ^ 2

noncomputable def applyRow {I : Type} [Fintype I] (K : I → I → ℝ) (i : I) (v : I → ℝ) :=
  ∑ j, K i j * v j

theorem weighted {I : Type} [Fintype I] (A B : I → I → ℝ) :
    (∑ i, applyRow A i (B i))^2 ≤ mass A * mass B := by
  simpa only [applyRow,mass,Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
    Finset.univ (fun z : I × I ↦ A z.1 z.2) (fun z ↦ B z.1 z.2)

theorem center_bound (hk : atRoot k ≤ k) (d : offer) :
    mass (center k hk d) ≤ cardS * cardI := by
  rw [mass,Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ column_energy k hk d t))

noncomputable def average (hk : atRoot k ≤ k) (d : offer) (K : Kernel) :=
  𝔼 s, applyRow K s (center k hk d s)

theorem average_bound (hk : atRoot k ≤ k) (d : offer) (K : Kernel) :
    (average k hk d K)^2 ≤ mass K * cardI / 2^N := by
  have hn : (2:ℝ)^N = cardS := by simp [Bits]
  rw [hn,average,Fintype.expect_eq_sum_div_card,div_pow]
  have h0 : 0 < cardS := by positivity
  refine (div_le_div_of_nonneg_right ((weighted K (center k hk d)).trans
    (mul_le_mul_of_nonneg_left (center_bound k hk d)
      (by unfold mass; positivity))) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

noncomputable def remainder (d : offer) (K : Kernel) :=
  if hk : atRoot k ≤ k then |𝔼 s, (center k hk d s s - applyRow K s (center k hk d s))| else 0

theorem remainder_bound (hk : atRoot k ≤ k) (h : (k+1)^5 ≤ remaining k) (d : offer)
    (K : Kernel) (hm : mass K ≤ NativeHints.budget k) :
    |diagonal k d - remainder k d K| ≤ NativeHints.loss k := by
  rw [diagonal,dite_eq_left hk,remainder,dite_eq_left hk]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [Finset.expect_sub_distrib,sub_sub_cancel]
  apply Real.le_sqrt (abs_nonneg _) (by positivity) |>.mpr
  rw [sq_abs]
  exact (average_bound k hk d K).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)) (by positivity)).trans
      (budget_le k h))

theorem iff_remainder (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (K : ∀ i, Bits (dimension i) → Bits (dimension i) → ℝ)
    (hm : ∀ᶠ i in atTop, mass (K i) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (remainder i (d i) (K i))) := by
  have he := negligible_ofReal_add (diagonal_error hl P d hd) loss_small
  constructor
  · intro ha
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ha he)
    filter_upwards [smaller,space,hm] with i hi hs ht
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (remainder_bound i hi hs (d i) (K i) ht)).1,
      neg_le_abs (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i) -
        diagonal i (d i))]
  intro ha
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ha he)
  filter_upwards [smaller,space,hm] with i hi hs ht
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (remainder_bound i hi hs (d i) (K i) ht)).2,
    le_abs_self (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i) -
      diagonal i (d i))]

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
