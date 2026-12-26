import FormalProof4FHE.LWE.GSWOneCircularNativeFlipSingle
import FormalProof4FHE.LWE.GSWOneCircularMaskProtocol

/-! # Tests chosen by the full secret on an encryption of a fixed message -/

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

/-- For each possible secret the circuit is fixed before drawing the batch.
There is no circuit cost for the selection from the family. -/
def Fits (D : Family) (m : ℕ) := ∀ s, Mixture S (D s) m

noncomputable def test (D : Family) (X : Obs) (s : Ks) :=
  Pr[= true | D s (save X)].toReal

noncomputable def table (D : Family) (t : Ks) (X : Obs) (s : Ks) :=
  test k D (X + stamp g pub t) s

noncomputable def difference (D : Family) (t s : Ks) :=
  observe k (D s) s t - score uniformView (D s)

noncomputable def gap (D : Family) (t : Ks) :=
  𝔼 s, |difference k D t s|

noncomputable def centered (hk : atRoot k ≤ k) (B : Scores) :=
  𝔼 s, |fluctuation (processed k hk B s) s|

theorem table_score (hk : atRoot k ≤ k) (D : Family) (t s : Ks) :
    fluctuation (processed k hk (table k D t) s) s = NativeSpan.center k hk (D s) s t := by
  have he : processed k hk (table k D t) s =
      NativeSpan.conditionalCell k hk (D s) t := by
    rw [← NativeSpan.processed_response]
    rfl
  rw [he]
  simp only [NativeSpan.center,NativeSpan.entry_given,fluctuation,NativeSpan.profile]

theorem comparison {m : ℕ} {ε δ : ℝ} (hk : atRoot k ≤ k)
    (h : NativeRounds.Transfer k hk m ε)
    (hv : ∀ d : offer, Mixture S d m → ∀ t, (𝔼 s, |observe k d s t -
      score uniformView d|) ≤ δ)
    (D : Family) (hd : Fits k D m) (t : Ks) :
    gap k D t ≤ ε + (ε + δ) + centered k hk (table k D t) := by
  have ht : (𝔼 s, |observe k (D s) s t - NativeSpan.entry k hk (D s) s t|) ≤ ε := by
    simp_rw [as_message]
    exact h (fun _ ↦ stamp g pub t) D hd
  have hu := Finset.expect_le Finset.univ_nonempty (fun s _ ↦
    NativeSpan.mean_error k hk h (D s) (hd s) (hv _ (hd s)) t)
  refine le_trans ?_ (add_le_add (add_le_add ht hu) le_rfl)
  rw [gap,centered,← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [table_score,difference,NativeSpan.center]
  let a := observe k (D s) s t
  let b := NativeSpan.entry k hk (D s) s t
  let c := 𝔼 u, NativeSpan.entry k hk (D s) u t
  let e := score uniformView (D s)
  change |a - e| ≤ |a - b| + |c - e| + |b - c|
  linarith only [abs_sub_le a b e,abs_sub_le b c e]

theorem reduction (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hi : atRoot i ≤ i) (D : Bits (dimension i) → ViewObserver i),
        Fits i D (P.eval i) → ∀ t, gap i D t ≤ ε i + centered i hi (table i D t) := by
  obtain ⟨ε,he,hu⟩ := NativeAux.transfer hl P
  obtain ⟨δ,hδ,hm⟩ := NativeSpan.uniform_labels hl P
  refine ⟨_,negligible_ofReal_add he (negligible_ofReal_add he hδ),?_⟩
  filter_upwards [hu,hm] with i ht ha
  exact fun hi ↦ comparison i hi (ht hi) ha

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
