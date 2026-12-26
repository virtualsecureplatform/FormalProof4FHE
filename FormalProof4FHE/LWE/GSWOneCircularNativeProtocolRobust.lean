import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolAdaptive

/-! # Removing an arbitrary sparse set from each row of a protocol table -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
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

open NativeSpan (fluctuation processed profile discrepancy Factored)
open Extrapolate (score)
variable {X Y U V : Type} [Fintype Y] [Fintype V]

def Robust (A : X → Y → ℝ) (L : ℕ) (η : ℝ) :=
  ∃ B, Approx B L η ∧ ∀ x, ∑ y, (A x y - B x y)^2 ≤ L

theorem sparse_robust {A B : X → Y → ℝ} {L : ℕ} {η : ℝ}
    (h : Approx B L η) (hu : ∀ x y, |A x y - B x y| ≤ 1)
    (hs : ∀ x, (Finset.univ.filter fun y ↦ A x y ≠ B x y).card ≤ L) :
    Robust A L η := by
  refine ⟨B,h,fun x ↦ ?_⟩
  refine le_trans ?_ (Nat.cast_le.mpr (hs x))
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro y _
  split
  · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hu x y) 2
  next he => rw [sub_eq_zero.mpr (not_not.mp he)]; norm_num

theorem pull_robust [Fintype X] {A : X → Y → ℝ} {L : ℕ} {η : ℝ} (h : Robust A L η)
    (u : U → X) (v : V ≃ Y) : Robust (fun x y ↦ A (u x) (v y)) L η := by
  obtain ⟨B,hB,he⟩ := h
  refine ⟨_,pull_approx hB u v,fun x ↦ ?_⟩
  exact (Equiv.sum_comp v (fun y ↦ (A (u x) y - B (u x) y)^2)).le.trans (he _)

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

local notation "O" => StoredParity.Circuit.View k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open Tangent.Clique (guessAt)
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw negateRows indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "GroupN" => Finset (Fin (dimension k))
local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k

theorem sparse_cost (hk : atRoot k ≤ k) (B : Scores)
    (h : ∀ X, ∑ t, (B X t)^2 ≤ NativeHints.budget k) :
    Factored (processed k hk B) (NativeHints.budget k) := by
  let v := fun i s : Ks ↦ if i = s then (1:ℝ) else 0
  refine ⟨Bits N,inferInstance,processed k hk B,v,?_,?_⟩
  · funext t T z
    simp [NativeSpan.productScore,v,mul_ite]
  have hn (s : Ks) : ∑ i, (v i s)^2 = 1 := by simp [v,ite_pow]
  simp only [NativeSpan.factorCost,hn,Finset.expect_const Finset.univ_nonempty,mul_one]
  refine Finset.expect_le Finset.univ_nonempty fun T _ ↦
    Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  let μ := NativeSpan.sampleGiven k hk T z
  refine le_trans (Finset.sum_le_sum fun s _ ↦ HelperEntropy.mean_square μ (fun X ↦ B X s)) ?_
  refine le_trans ?_ ((Span.mono_E μ h).trans_eq (expectation_const _ _))
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm.le

theorem centered_sub (hk : atRoot k ≤ k) (A B : Scores) :
    centered k hk A ≤ centered k hk (A - B) + centered k hk B := by
  rw [centered,centered,centered,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  have he : fluctuation (processed k hk (A-B) s) s =
      fluctuation (processed k hk A s) s - fluctuation (processed k hk B s) s := by
    simp only [fluctuation,NativeSpan.profile,processed,Pi.sub_apply,SquaredBias.expectation_sub,
      Finset.expect_sub_distrib]
    ring
  rw [he]
  simpa only [sub_zero] using abs_sub_le (fluctuation (processed k hk A s) s)
    (fluctuation (processed k hk B s) s) 0

theorem robust_centered (hk : atRoot k ≤ k) (hs : (k+1)^5 ≤ remaining k)
    (A : Scores) {η : ℝ} (h : Robust A (NativeHints.budget k) η) :
    centered k hk A ≤ NativeHints.loss k + (η + η + NativeHints.loss k) := by
  obtain ⟨B,hB,he⟩ := h
  refine (centered_sub k hk A B).trans (add_le_add ?_ (approximate_bound k hk hs _ hB))
  apply Real.le_sqrt (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) (by positivity) |>.mpr
  exact (NativeSpan.factored_bound _ (sparse_cost k hk (A-B) he)).trans (budget_le k hs)

theorem guess_swap (s t : Ks) : (guessAt s).symm t = (guessAt t).symm s := by
  ext i
  simp [guessAt,Parity.flipBy,Parity.combine,Bool.xor_comm]

theorem robust_disclosure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (hd : ∀ i, Efficient i (D i) (P.eval i)) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Robust (orbit i (D i)) (NativeHints.budget i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i))) := by
  obtain ⟨δ,hδ,hu⟩ := reduction hl P
  have hy := negligible_ofReal_add loss_small
    (negligible_ofReal_add (negligible_ofReal_add hη hη) loss_small)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeFlip.retry_small
    (negligible_ofReal_add hδ hy))
  filter_upwards [smaller,space,h,hu] with i hi hs ht he
  apply ENNReal.ofReal_le_ofReal
  refine (disclosed_le i _).trans (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty ?_))
  intro t _
  refine (he hi _ (fun s ↦ hd i _) t).trans (add_le_add le_rfl
    (robust_centered i hi hs _ ?_))
  have ha := pull_robust ht (fun X ↦ X + stamp (native i) (publicSamples i) t) (guessAt t).symm
  unfold table test
  simp_rw [fun s ↦ guess_swap i s t]
  exact ha

theorem robust_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Robust (orbit i (undo i (d i))) (NativeHints.budget i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := robust_disclosure hl (NativeFlip.cost P) (fun i ↦ undo i (d i))
    (fun i T ↦ NativeFlip.public_gates i P _ (hd i) T) η hη h
  simp_rw [undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
