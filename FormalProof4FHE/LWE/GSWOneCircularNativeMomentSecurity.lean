import FormalProof4FHE.LWE.GSWOneCircularNativeMomentParameters

/-! # Security for adaptive queries to the orientation bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
open Prediction
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeOrientation (PairTest maskedGap randomGap unpacked normal select)
open NativeProtocol (undo)
open NativeBias (orbitBits)
open GSWStoredSecurityView GSWMixedStoredView
open BooleanRestriction (Short bitValue value_abs)
open NativeHybrid (Certified)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k

variable {n u t : ℕ}

def Trees (t : ℕ) (F : Bits n → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → Bits n → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, Short t (f i)) ∧ (∀ s, F s = ∑ i, p i * bitValue (f i s))

theorem Trees.readable {F : Bits n → ℝ} (h : Trees t F) (ht : t+u ≤ n+1) :
    Readable u F := by
  obtain ⟨I,hI,p,f,hp,hs,hf,he⟩ := h
  exact ⟨I,hI,p,fun i ↦ bitValue ∘ f i,hp,hs,fun _ _ ↦ value_abs _,
    fun i ↦ short_leaves (hf i) ht,he⟩

theorem Readable.flip {F : Bits n → ℝ} (h : Readable u F) (a : Bits n) :
    Readable u (fun s ↦ F (Parity.combine s a)) := by
  obtain ⟨I,hI,p,f,hp,hs,hf,hl,he⟩ := h
  refine ⟨I,hI,p,fun i s ↦ f i (Parity.combine s a),hp,hs,
    fun i s ↦ hf i _,?_,fun s ↦ he _⟩
  intro i
  obtain ⟨L,hL⟩ := hl i
  refine ⟨fun s ↦ L (Parity.combine s a),fun s y hy ↦ hL _ _ ?_⟩
  intro j hj
  exact congrArg (fun b ↦ b ^^ a j) (hy j hj)

theorem certified {E : Finset (Fin N) → ViewObserver k}
    (h : ∀ X, Readable (reserve k) (orbitBits k E X)) :
    Certified k E ((1/2:ℝ)^k) :=
  ⟨_,(valid k).2.1,accurate k (valid k) _ h⟩

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∀ X, Readable (reserve i) (orbitBits i (undo i (D i)) X)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply NativeHybrid.original_secure hl P D hd _ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h] with i hi
  exact certified i hi

theorem disclosed_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, NativeProtocol.Efficient i (E i) (P.eval i))
    (h : ∀ᶠ i in atTop, ∀ X, Readable (reserve i) (orbitBits i (E i) X)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.disclosed i (E i))) := by
  apply NativeHybrid.disclosure_secure hl P E he _ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h] with i hi
  exact certified i hi

local notation "Ks" => Bits (dimension k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

noncomputable def response (D : PairTest) (X : Obs) (s : Ks) :=
  Pr[= true | D k (save (normal k X),s)].toReal

theorem orbit_eq (D : PairTest) (X : Obs) :
    orbitBits k (undo k (D k ∘ unpacked k)) X =
      fun s ↦ response k D X (Parity.combine s (select k X)) := by
  funext s
  simp only [orbitBits,NativeProtocol.orbit,undo,Tangent.Clique.Direct.Complement.applyTo,
    Tangent.Clique.Direct.Complement.publicMap,Function.comp_apply,readView_storeTranscript]
  change Pr[= true | D k (unpacked k (save (NativeOrientation.act k s X)))].toReal = _
  rw [NativeOrientation.unpacked_act]
  rfl

theorem pair_secure (hl : Hard dimension) (P : Polynomial ℕ) (D : PairTest)
    (hd : NativeOrientation.Efficient P D)
    (h : ∀ᶠ i in atTop, ∀ X, Readable (reserve i) (response i D X)) :
    negligible (fun i ↦ ENNReal.ofReal (randomGap i (D i))) := by
  have hs := NativeOrientation.back_size hd
  have hc : ∀ᶠ i in atTop, ∀ X,
      Readable (reserve i) (orbitBits i (undo i (D i ∘ unpacked i)) X) := by
    filter_upwards [h] with i hi
    intro X
    rw [orbit_eq]
    exact (hi X).flip _
  have hm : negligible (fun i ↦ ENNReal.ofReal (maskedGap i (D i))) := by
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (original_secure hl _ _ hs hc) NativeFlip.retry_small)
    have he := neg_le_abs _ |>.trans (NativeOrientation.unpacked_gap i (D i))
    linarith
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add hm (NativeOrientation.gap_close hl hd))
  linarith [neg_le_abs (maskedGap i (D i) - randomGap i (D i))]

/-- After seeing the full normalized batch, a randomized test may read
up to n − reserve bits of the supplied vector, choosing positions in response
to earlier answers. Only the original joint test has a circuit cost
requirement. The decision trees can be chosen separately for each batch. -/
theorem adaptive_secure (hl : Hard dimension) (P : Polynomial ℕ) (D : PairTest)
    (hd : NativeOrientation.Efficient P D)
    (h : ∀ᶠ i in atTop, ∀ X, Trees (dimension i - reserve i + 1) (response i D X)) :
    negligible (fun i ↦ ENNReal.ofReal (randomGap i (D i))) := by
  apply pair_secure hl P D hd
  filter_upwards [h,vanishing 1] with i hi hn
  rw [one_mul] at hn
  exact fun X ↦ (hi X).readable (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMoment
