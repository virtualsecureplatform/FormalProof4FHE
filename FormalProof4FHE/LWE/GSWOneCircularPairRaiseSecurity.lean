import FormalProof4FHE.LWE.GSWOneCircularPairRaiseComparison

/-! # The single-column comparison and its count-selected variant -/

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

/-! ## The fixed compressed comparison with independent inner columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))

local notation "vec" => Pair k T → ZMod (modulus (atRoot k))
local notation "raw" => Matrix {i : Fin (dimension k) // i ∈ T} (Pair k T)
  (ZMod (modulus (atRoot k)))

/-- A single independent uniform column and medium error per unordered pair. -/
noncomputable def standard (z : Ks → (vec)) : Law k T := fun s ↦ do
  let C ← $ᵗ (raw)
  let e ← ProbComp.sampleIID (Fintype.card (Pair k T)) (NativeExtend.medium m)
  return (C,form k T s C + z s + e ∘ Fintype.equivFin (Pair k T))

theorem standard_valid (z : Ks → (vec)) : Valid k T (standard k T z) z := by
  intro s x hx
  simp only [standard,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨C,_,e,he,rfl⟩ := hx
  exact ⟨e ∘ Fintype.equivFin (Pair k T),
    fun p ↦ legal k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he _),rfl⟩

noncomputable def trial (d : ℕ) (D : offer) (A B : Law k T) :=
  if hk : m ≤ k then gap k T hk d D A B else 0

end

open PrecisionGates (twoWidths twoWidths_fits)
open InternalCounts (firstSet activeCount first_size)

theorem circular_iff (hl : Hard twoWidths)
    (A B : ∀ i, Law i (firstSet i))
    (ha : ∀ᶠ i in atTop, Valid i (firstSet i) (A i) (mark i (firstSet i)))
    (hb : ∀ᶠ i in atTop, Valid i (firstSet i) (B i) 0) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (trial i (firstSet i) (twoWidths (atRoot i)) (D i) (A i) (B i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,ρ,he,hr,hh⟩ := InternalCounts.bounds twoWidths twoWidths_fits hl P
    have hv := negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add hr hr)
    have hw := negligible_ofReal_add NativeHints.penalty_small he
    refine negligible_of_eventuallyLE ?_
      (negligible_ofReal_add (h P D hD)
        (negligible_ofReal_add hv (negligible_ofReal_add hw hw)))
    filter_upwards [hh,ha,hb,first_size,smaller] with i hi hA hB ht hk
    simp only [trial,hk,↓reduceDIte]
    apply ENNReal.ofReal_le_ofReal
    have hx := finite i (firstSet i) hk hi.1 hi.2 (hD i) ht.ge hA hB
    linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem standard_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        (trial i (firstSet i) (twoWidths (atRoot i)) (D i)
          (standard i (firstSet i) (mark i (firstSet i))) (standard i (firstSet i) 0))) :=
  circular_iff hl _ _ (Eventually.of_forall fun _ ↦ standard_valid _ _ _)
    (Eventually.of_forall fun _ ↦ standard_valid _ _ _)

/-! ## A sufficient signed game with exterior bits and counts -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))

noncomputable def selected {d : ℕ} (hk : m ≤ k) (D : offer) (A B : Law k T)
    (C : mat d) (V : Label k T → im d → obs) :=
  |𝔼 s, (inner k T hk D (A s) (V (record k T s) (BinaryAux.code C s)) -
    inner k T hk D (B s) (V (record k T s) (BinaryAux.code C s)))|

def Safe (hk : m ≤ k) (d : ℕ) (D : offer) (A B : Law k T) (δ : ℝ) :=
  ∀ (C : mat d) (V : Label k T → im d → obs), selected k T hk D A B C V ≤ δ

theorem bound {hk : m ≤ k} {d : ℕ} {D : offer} {A B : Law k T} {δ : ℝ}
    (h : Safe k T hk d D A B δ) :
    gap k T hk d D A B ≤ δ := by
  let f (X : Ks → obs) (s : Ks) :=
    let off := X s + adjust k T (record k T s)
    inner k T hk D (A s) off - inner k T hk D (B s) off
  have he : gap k T hk d D A B =
      |expectation (BinaryAux.draw k d) fun X ↦ 𝔼 s, f X s| := by
    rw [HelperEntropy.exchange]
    simp only [f,gap,replace,SquaredBias.expectation_sub]
  rw [he]
  have hs : ∀ X ∈ support (BinaryAux.draw k d), |𝔼 s, f X s| ≤ δ := by
    intro X hX
    obtain ⟨C,v,hv⟩ := JointCompression.project k d X hX
    simp only [f,hv]
    exact h C (fun l t ↦ v t + adjust k T l)
  have hv := mean (BinaryAux.draw k d) (fun X ↦ 𝔼 s, f X s) (fun _ ↦ 0)
    (δ := δ) (fun X hX ↦ by simpa only [sub_zero] using hs X hX)
  rwa [expectation_const,sub_zero] at hv

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRaise
