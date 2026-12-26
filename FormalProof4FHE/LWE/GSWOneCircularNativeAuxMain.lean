import FormalProof4FHE.LWE.GSWOneCircularNativeAuxDraw

/-! # Security of the second observation after a simulated first observation -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAux
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)

abbrev Observer (i : ℕ) := StoredParity.Circuit.View i → ViewObserver i

def second (d : Observer k) (s t : Ks) : ViewObserver k :=
  fun y ↦ NativeHints.translated k s (stamp g pub t) >>= d y

def SmallBoth (d : Observer k) (b : ℕ) :=
  (∀ y, Mixture S (d y) b) ∧ ∀ s t, Mixture S (second k d s t) b

noncomputable def decision (d : Observer k) (s : Ks) (μ : ProbComp O) :=
  |Extrapolate.score μ (second k d s s) - Extrapolate.score μ (second k d s (blank k))|

theorem observed (d : Observer k) (s t : Ks) (y : O) :
    Pr[= true | second k d s t y].toReal = observe k (d y) s t := by
  rw [as_message]
  rfl

theorem draw_score (hk : atRoot k ≤ k) (d : Observer k) (s t : Ks) (z : Obs) :
    Extrapolate.score (compressedView k hk s z) (second k d s t) =
      expectation (draw k hk) (fun F ↦ observe k (d (save (F s + z))) s t) := by
  simp only [Extrapolate.score,compressedView,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,expectation_pure,observed]

theorem abs_average {α : Type} [Fintype α] (μ : ProbComp α) (f v : α → ℝ) :
    |expectation μ f - expectation μ v| ≤ expectation μ (fun x ↦ |f x - v x|) := by
  rw [← SquaredBias.expectation_sub]
  unfold expectation
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg])

theorem draw_decision (hk : atRoot k ≤ k) (d : Observer k) (s : Ks) (z : Obs) :
    decision k d s (compressedView k hk s z) ≤
      expectation (draw k hk) (fun F ↦ difference k (d (save (F s + z))) s s) := by
  rw [decision,draw_score,draw_score]
  exact abs_average _ _ _

theorem simulated (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (J : Type) [Fintype J] (l : ℕ),
      Fintype.card J ≤ 2^l →
      ∀ (a : Bits (dimension i) → J) (z : J → HelperEntropy.Observation i) (d : J → Observer i),
        (∀ j y, Mixture (StoredParity.Circuit.wires i) (d j y) (P.eval i)) →
        (∀ j y, DescribedAt i (d j y) (l + bits i)) →
        (𝔼 s, decision i (d (a s)) s (compressedView i hk s (z (a s)))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := adaptive hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro hk J _ l hj a z d hd ht
  refine (Finset.expect_le_expect fun s _ ↦ draw_decision i hk (d (a s)) s (z (a s))).trans ?_
  rw [← HelperEntropy.exchange]
  conv_rhs => rw [← expectation_const (draw i hk) (ε i)]
  apply supported
  intro F hF
  obtain ⟨b,v,hb⟩ := draw_short i hk F hF
  let U := HelperEntropy.Image i
  let w := fun j : J × U ↦ storeTranscript (native i) (n := dimension i) (p := publicSamples i)
    (v j.2 + z j.1)
  have hc : Fintype.card (J × U) ≤ 2^(l + bits i) := by
    rw [Fintype.card_prod,image_card,pow_add]
    exact Nat.mul_le_mul_right _ hj
  simp only [hb]
  exact hi _ _ hc (fun s ↦ (a s,b s)) (fun j ↦ d j.1 (w j))
    (fun j ↦ hd _ _) (fun j ↦ ht _ _)

/-! ## An independent same-secret auxiliary batch before the self-key challenge -/

theorem four_terms (a b c e : ℝ) :
    |a - b| ≤ |a - c| + |b - e| + |c - e| := by
  calc
    _ = |(a - c) - (b - e) + (c - e)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)

theorem auxiliary (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (J : Type) [Fintype J] (l : ℕ), Fintype.card J ≤ 2^l →
      ∀ (a : Bits (dimension i) → J) (z : J → HelperEntropy.Observation i) (d : J → Observer i),
        (∀ j, SmallBoth i (d j) (P.eval i)) →
        (∀ j y, DescribedAt i (d j y) (l + bits i)) →
        (𝔼 s, decision i (d (a s)) s (NativeHints.translated i s (z (a s)))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := transfer hl P
  obtain ⟨δ,hδ,h'⟩ := simulated hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add he he) hδ,?_⟩
  filter_upwards [smaller,h,h'] with i hi hm hs
  intro J _ l hj a z d hd ht
  have hA := hm hi (fun s ↦ z (a s)) (fun s ↦ second i (d (a s)) s s)
    (fun s ↦ (hd (a s)).2 _ _)
  have hB := hm hi (fun s ↦ z (a s)) (fun s ↦ second i (d (a s)) s (blank i))
    (fun s ↦ (hd (a s)).2 _ _)
  refine le_trans ?_ (add_le_add (add_le_add hA hB)
    (hs hi J l hj a z d (fun j ↦ (hd j).1) ht))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ four_terms _ _ _ _

noncomputable def gap (z : Obs) (d : Observer k) :=
  𝔼 s, decision k d s (NativeHints.translated k s z)

theorem auxiliary_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (z : HelperEntropy.Observation i) (d : Observer i),
        SmallBoth i d (P.eval i) → (∀ y, DescribedAt i (d y) (bits i)) →
        gap i z d ≤ ε i := by
  obtain ⟨ε,he,h⟩ := auxiliary hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro z d hd ht
  exact hi Unit 0 (by simp) (fun _ ↦ ()) (fun _ ↦ z) (fun _ ↦ d) (fun _ ↦ hd)
    (by simpa only [zero_add] using fun _ : Unit ↦ ht)

end FormalProof4FHE.LWE.GSWOneCircular.NativeAux
