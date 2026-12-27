import FormalProof4FHE.LWE.GSWOneCircularPairRaiseColumns

/-! # A two-sided estimate for the original advantage -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairRaise

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

/-! ## Independent compression with side coins averaged first -/

section

theorem mean {α : Type} [Fintype α] (μ : ProbComp α) (f g : α → ℝ) {δ : ℝ}
    (h : ∀ x ∈ support μ, |f x - g x| ≤ δ) :
    |expectation μ f - expectation μ g| ≤ δ :=
  (NativeAux.abs_average μ f g).trans ((supported μ h).trans_eq (expectation_const μ δ))

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "adj" => observeBody k
local notation "obs" => HelperEntropy.Observation k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "m" => atRoot k
local notation "mag" => LatticeCrypto.centeredRepr
variable (T : Finset (Fin (dimension k)))

local notation "vec" => Pair k T → ZMod (modulus (atRoot k))
local notation "raw" => Matrix {i : Fin (dimension k) // i ∈ T} (Pair k T)
  (ZMod (modulus (atRoot k)))

abbrev Batch := (raw) × (vec)

abbrev Law := Ks → ProbComp (Batch k T)

def Valid (Z : Law k T) (z : Ks → (vec)) :=
  ∀ s, ∀ x ∈ support (Z s), ∃ e : vec, (∀ p, (mag (e p)).natAbs ≤ limit k) ∧
    x.2 = form k T s x.1 + z s + e

noncomputable def inner (hk : m ≤ k) (D : offer) (μ : ProbComp (Batch k T))
    (v : obs) := expectation μ (fun x ↦ test k D (v + upload k T hk x))

noncomputable def translate (hk : m ≤ k) (D : offer) (Z : Law k T) (s : Ks) :=
  expectation (Z s) (fun x ↦ score (translated k s
    (upload k T hk x + adjust k T (record k T s))) D)

noncomputable def replace (hk : m ≤ k) (D : offer) (Z : Law k T) (s : Ks) (d : ℕ) :=
  expectation (BinaryAux.draw k d)
    (fun X ↦ inner k T hk D (Z s) (X s + adjust k T (record k T s)))

theorem perturb (D : offer) (s : Ks) (v y : Y) (hy : ∀ j, (mag (y j)).natAbs ≤ weight k) :
    |adj D s (v + y) - adj D s v| ≤ penalty k := by
  rw [NativeHints.body_formula,NativeHints.body_formula]
  apply PlantedMasks.uniform_bound
  intro A
  unfold NativeHints.trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (flood _ _ _ _ _ hy (fun b ↦ D (save (A,b))))

theorem lift_close (hk : m ≤ k) (D : offer) (s : Ks)
    {Z : Law k T} {z : Ks → (vec)} (h : Valid k T Z z) :
    |translate k T hk D Z s - adj D s (body k T s + place k T hk (z s))| ≤ penalty k := by
  rw [translate,← expectation_const (Z s) (adj D s _)]
  refine mean _ _ _ fun x hx ↦ ?_
  obtain ⟨e,he,hr⟩ := h s x hx
  rcases x with ⟨C,b⟩
  change b = _ at hr
  rw [hr,shift,value]
  exact perturb k D s _ _ (place_small k T hk e he)

theorem exchange {I : Type} [Fintype I] (D : offer) (s : Ks)
    {d : ℕ} {ε : ℝ} (h : SourceRank.Close k d D ε) (μ : ProbComp I) (f : I → obs) (a : obs) :
    |expectation μ (fun x ↦ score (translated k s (f x + a)) D) -
      expectation (BinaryAux.draw k d)
        (fun X ↦ expectation μ fun x ↦ test k D (X s + a + f x))| ≤ ε := by
  rw [swapE (BinaryAux.draw k d) μ (fun X x ↦ test k D (X s + a + f x))]
  refine mean _ _ _ fun x _ ↦ ?_
  have hh := h s (f x + a)
  rw [JointCompression.rewrite] at hh
  simp only [add_assoc _ a (f x),add_comm a (f x)]
  exact hh

theorem compress (hk : m ≤ k) (D : offer) (s : Ks)
    {d : ℕ} {ε : ℝ} (h : SourceRank.Close k d D ε) (Z : Law k T) :
    |translate k T hk D Z s - replace k T hk D Z s d| ≤ ε :=
  exchange k D s h (Z s) (upload k T hk) (adjust k T (record k T s))

end

end

/-! ## A signed comparison with a common compressed base -/

section

theorem signed {I : Type} [Fintype I] [Nonempty I] (f g a b : I → ℝ) {ε : ℝ}
    (hf : ∀ s, |f s - a s| ≤ ε) (hg : ∀ s, |g s - b s| ≤ ε) :
    abs (|𝔼 s, (f s - g s)| - |𝔼 s, (a s - b s)|) ≤ ε + ε := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hf s) (hg s))

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))

noncomputable def gap (hk : m ≤ k) (d : ℕ) (D : offer) (A B : Law k T) :=
  |𝔼 s, (replace k T hk D A s d - replace k T hk D B s d)|

theorem near (hk : m ≤ k) (D : offer) (s : Ks) {d : ℕ} {ε : ℝ}
    (h : SourceRank.Close k d D ε) {Z : Law k T} {z}
    (hz : Valid k T Z z) :
    |adj D s (body k T s + place k T hk (z s)) - replace k T hk D Z s d| ≤ penalty k + ε := by
  exact (abs_sub_le _ (translate k T hk D Z s) _).trans
    (add_le_add ((abs_sub_comm _ _).trans_le (lift_close k T hk D s hz))
      (compress k T hk D s h Z))

theorem finite (hk : m ≤ k) {d g : ℕ} {D : offer} {ε ρ : ℝ}
    (h : Close k d g ε) (ho : InternalCounts.Ordinary k (reserve k d) g ρ)
    (hD : Mixture wire D g) (ht : reserve k d ≤ T.card)
    {A B : Law k T} (ha : Valid k T A (mark k T)) (hb : Valid k T B 0) :
    |adv D - gap k T hk d D A B| ≤
      (penalty k + (ρ+ρ)) + ((penalty k + ε) + (penalty k + ε)) := by
  refine (abs_sub_le _ (NativeHints.internalGap k T D) _).trans (add_le_add
    ((NativeHints.residual_bound k T D).trans
      (add_le_add le_rfl (InternalCounts.labeled k ho hD T ht))) ?_)
  rw [gap,NativeHints.internalGap]
  refine signed (I := Ks) _ _ _ _ (fun s ↦ ?_) (fun s ↦ ?_)
  · simpa only [signal] using near k T hk D s (h _ hD) ha
  simpa only [Pi.zero_apply,map_zero,add_zero] using near k T hk D s (h _ hD) hb

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRaise
