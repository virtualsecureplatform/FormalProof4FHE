import FormalProof4FHE.LWE.GSWOneCircularNativeTransposeDifferent

/-! # Reusing a secret in the transposed response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTranspose
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open NativeHints (translated)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Box" => Fin (dimension k) → Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "Reader" => HelperEntropy.Observation k → ViewObserver k
local notation "raw" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
open NativeParity (accept)

abbrev PairObserver (i : ℕ) := HelperEntropy.Observation i → ViewObserver i
abbrev Interior (i : ℕ) :=
  Fin (dimension i) → Matrix (Fin (dimension i)) (Fin (count i)) (ZMod (modulus i))

/-- The reader can use the pad to select a different test at each value.
Only the test on the stored difference has a circuit budget. -/
noncomputable def game (T : Box) (s t : Ks) (D : Reader) :=
  responses (fresh k) mark T s t (fun W ↦ accept (raw (D W)))

noncomputable def reuse (T : Box) (D : Reader) := 𝔼 s, game k T s s D
noncomputable def other (T : Box) (t : Ks) (D : Reader) := 𝔼 s, game k T s t D
noncomputable def independent (T : Box) (D : Reader) := 𝔼 t, other k T t D
noncomputable def benchmark (D : Reader) := 𝔼 W, score idealView (D W)

theorem game_eq (T : Box) (s t : Ks) (D : Reader) :
    game k T s t D =
      𝔼 W, score (translated k s (shift mark t W)) (D W) := by
  rw [game,responses_eq]
  simp only [shifted_eq,NativePublic.run,score,NativeHints.translated,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind,liftObserver]

theorem reuse_eq (T : Box) (D : Reader) :
    reuse k T D = 𝔼 W, score realView (D W) := by
  simp only [reuse,game,diagonal,shifted_eq,NativePublic.real_eq]
  rw [Finset.expect_comm]

theorem different_eq (T : Box) (s t : Ks) (D : Reader)
    {i : Fin (dimension k)} (h : t i ≠ s i) (hd : Omits i (fun W ↦ raw (D W))) :
    game k T s t D = benchmark k D := by
  unfold game benchmark
  simp only [NativePublic.ideal_eq]
  exact different _ _ _ _ _ h _ hd

theorem single (T : Box) (s t : Ks) (D : offer) (h : t ≠ s) :
    game k T s t (fun _ ↦ D) = score idealView D := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [different_eq k T s t _ hi (fun _ _ ↦ rfl),benchmark]
  exact Finset.expect_const Finset.univ_nonempty _

/-! ## Binary LWE when the second key is fixed independently -/

def Bounded (P : Polynomial ℕ) (D : ∀ i, PairObserver i) :=
  ∀ i W, Mixture (StoredParity.Circuit.wires i) (D i W) (P.eval i)

theorem fixed_comparison (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (T : Interior i) (t : Bits (dimension i)) (D : PairObserver i),
        (∀ W, Mixture (StoredParity.Circuit.wires i) (D W) (P.eval i)) →
        |other i T t D - benchmark i D| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := NativeHints.stored_bound hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,HelperEntropy.space] with i hi hs
  intro T t D hD
  have hc : 2 * Fintype.card Unit ≤ NativeHints.budget i := by
    have hu : 1 ≤ HelperEntropy.remaining i := (show 0 < (i+1)^5 by positivity).trans_le hs
    simpa only [Fintype.card_unit,mul_one,pow_one,NativeHints.budget] using
      Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  simp only [other,game_eq,benchmark]
  rw [Finset.expect_comm]
  refine uniform_average _ _ fun W ↦ ?_
  rw [← Finset.expect_const (ι := Bits (dimension i)) Finset.univ_nonempty
    (score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (D W)),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (hi Unit hc (fun _ ↦ ()) (fun _ ↦ shift (stamp (native i) (publicSamples i)) t W)
      (fun _ ↦ D W) (fun _ ↦ hD W))

theorem independent_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (T : ∀ i, Interior i) (D : ∀ i, PairObserver i) (hd : Bounded P D) :
    negligible (fun i ↦ ENNReal.ofReal |independent i (T i) (D i) - benchmark i (D i)|) := by
  obtain ⟨ε,hε,h⟩ := fixed_comparison hl P
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [h] with i hi
  apply ENNReal.ofReal_le_ofReal
  unfold independent
  rw [← Finset.expect_const (ι := Bits (dimension i)) Finset.univ_nonempty (benchmark i (D i)),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun t _ ↦ hi _ t _ (hd i))

/-! ## Equivalence for the original stored-key game -/

noncomputable def cost (T : Box) (D : Reader) :=
  |reuse k T D - independent k T D|

def Secure (T : ∀ i, Interior i) :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, PairObserver i), Bounded P D →
    negligible (fun i ↦ ENNReal.ofReal (cost i (T i) (D i)))

theorem select (T : Box) (D : Reader) :
    ∃ W, |reuse k T D - benchmark k D| ≤
      |score realView (D W) - score idealView (D W)| := by
  obtain ⟨W,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun Z ↦ |score realView (D Z) - score idealView (D Z)|) Finset.univ_nonempty
  refine ⟨W,?_⟩
  rw [reuse_eq,benchmark,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty h)

theorem secure_of_circular (hl : Hard dimension) (T : ∀ i, Interior i) (hc : Circular) :
    Secure T := by
  intro P D hd
  choose W hw using fun i ↦ select i (T i) (D i)
  have hx := NativeFlip.real_to_ideal hl hc P (fun i ↦ D i (W i)) (fun i ↦ hd i _)
  refine negligible_of_le ?_ (negligible_ofReal_add hx (independent_secure hl P T D hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold cost
  exact (abs_sub_le _ _ _).trans (add_le_add (hw i) (abs_sub_comm _ _).le)

theorem circular_of_secure (hl : Hard dimension) (T : ∀ i, Interior i) (h : Secure T) :
    Circular := by
  intro P d hd
  let D : ∀ i, PairObserver i := fun i _ ↦ d i
  have hb : Bounded P D := fun i _ ↦ hd i
  have hu := negligible_ofReal_add (h P D hb) (independent_secure hl P T D hb)
  refine negligible_of_le ?_ (negligible_ofReal_add hu (NativeFlip.zero_to_ideal hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (abs_sub_comm _ _).le)
  have hn := abs_sub_le (reuse i (T i) (D i)) (independent i (T i) (D i)) (benchmark i (D i))
  unfold cost
  simpa only [reuse_eq,benchmark,D,Finset.expect_const Finset.univ_nonempty] using! hn

theorem circular_iff (hl : Hard dimension) (T : ∀ i, Interior i) :
    Circular ↔ Secure T :=
  ⟨secure_of_circular hl T,circular_of_secure hl T⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeTranspose
