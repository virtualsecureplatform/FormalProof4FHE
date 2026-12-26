import FormalProof4FHE.LWE.GSWOneCircularSparseSelectChoice

/-! # Binary LWE after selecting a block from any polynomial list -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseSelect
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed hiding size


open NativeLibrary (Free first first_free first_gate firstCost validCost)
open DigitSchedule (Cheap expand expanded)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open DigitSlice (Observers Secure)
open Finset

/-! ## Applying binary LWE on each event of the partition -/

section

variable (k : ℕ) {m d t : ℕ}
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "Cells" => Finset (Fin (dimension k))
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Idx" => Fin (m+1)
local notation "Book" => Fin (m+1) → Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

theorem finite (U P J : Polynomial ℕ) (hm : m+1 ≤ U.eval k)
    {δ ε : ℝ} (hp : Price k (fresh k) d (Cost (gates U P J)) 1 δ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (L : Book) (hl : ∀ i, d ≤ (L i).card)
    (H : Flags) (f : Fn) (hh : ∀ x, f x = true → ∃ i, Free (L i) (H x))
    (hr : Restores k H f ε) (hg : Cheap k H (J.eval k)) (hc : Builds S {f} (P.eval k)) :
    advantage g N pub (fresh k) (tap f) ≤ ((U.eval k : ℕ):ℝ) * (ε + δ + δ) := by
  let G (i : Idx) : offer := tap (keep k L H f i)
  let p (_ : Idx) : ℝ := 1
  have he (x : view) : |Sketch.accept (pure (f x)) - ∑ i, p i * Sketch.accept (G i x)| ≤ 0 := by
    simp only [p,G,one_mul,partition,sub_self,abs_zero,le_refl]
  have hu : ∑ i, |p i| ≤ ((U.eval k : ℕ) : ℝ) := by simpa [p] using (Nat.cast_le (α := ℝ)).mpr hm
  have ht (i : Idx) : advantage g N pub (fresh k) (G i) ≤ ε + δ + δ := by
    have ha := NativeSize.comparison k (gates U P J) hp hδ _ (keep_size k U P J hm L H hg f hc i)
      (fun _ ↦ L i) (fun _ _ _ ↦ rfl)
    have hz : shortfall k d (L i) = 0 := ite_eq_right (not_lt.mpr (hl i))
    simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at ha
    exact ha.trans (add_le_add (add_le_add (hr.keep_le k L hh i) le_rfl) le_rfl)
  simpa only [add_zero] using
    PrecisionTrace.combine k (tap f) p G hu (by positivity : 0 ≤ ε + δ + δ) ht he

/-- All labels may use the entire observer input. Only accepted inputs
need a block on which the selected observer is inexpensive to restore. -/
def Eligible (d m p r : ℕ) (ε : ℝ) (f : Fn) :=
  Builds S {f} p ∧ ∃ (H : Flags) (L : Fin (m+1) → Cells),
    Cheap k H r ∧ Restores k H f ε ∧ (∀ i, d ≤ (L i).card) ∧
    ∀ x, f x = true → ∃ i, Free (L i) (H x)

theorem of_few (P J : Polynomial ℕ) (a : ℕ) (hn : SparseCover.size d (allowance a k) ≤ N)
    {ε : ℝ} (H : Flags) (f : Fn) (hc : Builds S {f} (P.eval k))
    (hg : Cheap k H (J.eval k)) (hr : Restores k H f ε)
    (hf : ∀ x, f x = true →
      SparseCover.Few (SparseCover.size d (allowance a k)) (allowance a k) (H x)) :
    Eligible k d (SparseCover.last N (allowance a k)) (P.eval k) (J.eval k) ε f := by
  obtain ⟨L,hL,hg'⟩ := SparseCover.library (allowance_pos k a) hn
  exact ⟨hc,H,L,hg,hr,hL,fun x hx ↦ hg' _ (hf x hx)⟩

end

/-! ## Combining the selected tests with signed weights -/

section

variable (k : ℕ) {m d t : ℕ}
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

/-- Each deterministic test can use its own list, its own flags and
a different decomposition on each accepted input. -/
def Expansion (d n r u v : ℕ) (ε : ℝ) (F : offer) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∑ i, |w i|) ≤ v ∧
    (∀ i, ∃ m, m+1 ≤ u ∧ Eligible k d m n r ε (f i)) ∧
    ∀ X, |Sketch.accept (F X) - ∑ i, w i * Sketch.accept (pure (f i X))| ≤ η

theorem mixture {n r u : ℕ} {ε : ℝ} (F : offer) {I : Type} [Fintype I] (w : I → ℝ)
    (f : I → (Fn)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, ∃ m, m+1 ≤ u ∧ Eligible k d m n r ε (f i))
    (he : ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))) :
    Expansion k d n r u 1 ε F 0 := by
  refine ⟨I,inferInstance,w,f,?_,h,?_⟩
  · simp only [abs_of_nonneg (hw _),hs,Nat.cast_one,le_refl]
  simp only [he,sub_self,abs_zero,le_refl,implies_true]

theorem sum_bound (U P J : Polynomial ℕ) {δ ε η : ℝ} {v : ℕ}
    (hp : Price k (fresh k) d (Cost (gates U P J)) 1 δ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (F : offer) (h : Expansion k d (P.eval k) (J.eval k) (U.eval k) v ε F η) :
    advantage g N pub (fresh k) F ≤
      v * (((U.eval k : ℕ):ℝ) * (ε + δ + δ)) + η + η := by
  obtain ⟨I,hI,w,f,hm,ht,he⟩ := h
  have ha : 0 ≤ ((U.eval k : ℕ) : ℝ) * (ε + δ + δ) := by positivity
  refine PrecisionTrace.combine k F w (fun i ↦ tap (f i)) hm ha ?_ he
  intro i
  obtain ⟨m,hb,hc,H,L,hg,hr,hl,hs⟩ := ht i
  exact finite k U P J hb hp hδ hε L hl H _ hs hr hg hc

end

/-! ## Adaptive exceptions under ordinary binary LWE -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem family (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (U P J V : Polynomial ℕ) (ε η : ℕ → ℝ)
    (hn : ∀ᶠ i in atTop, 0 ≤ ε i)
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hz : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (F : Observers)
    (h : ∀ᶠ i in atTop, Expansion i (d (atRoot i)) (P.eval i) (J.eval i) (U.eval i)
      (V.eval i) (ε i) (F i) (η i)) : Secure fresh F := by
  obtain ⟨δ,hδ,hu⟩ := NativeScale.pricing d hd hl (queryPoly (gates U P J)) 1
  have hc := scaled V (scaled U (negligible_ofReal_add (negligible_ofReal_add he hδ) hδ))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add hc hz) hz)
  filter_upwards [h,hn,hu] with i hi ha hv
  rw [Polynomial.eval_one] at hv
  exact ENNReal.ofReal_le_ofReal (sum_bound i U P J hv.2 hv.1 ha _ hi)

end

section

variable (k : ℕ) {m d t : ℕ}
local notation "offer" => ViewObserver k
local notation "Flags" => StoredParity.Circuit.View k → Finset (Triangle.Index (dimension k))
local notation "Fn" => StoredParity.Circuit.View k → Bool
local notation "S" => StoredParity.Circuit.wires k

def Flagged (a d n r : ℕ) (ε : ℝ) (F : offer) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, Builds S {f i} n ∧ ∃ H : Flags, Cheap k H r ∧ Restores k H (f i) ε ∧
      ∀ x, f i x = true →
        SparseCover.Few (SparseCover.size d (allowance a k)) (allowance a k) (H x)) ∧
    ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))

theorem flagged (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (a : ℕ) (P J : Polynomial ℕ) (ε : ℕ → ℝ)
    (hn : ∀ᶠ i in atTop, 0 ≤ ε i)
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (F : Observers)
    (h : ∀ᶠ i in atTop, SparseCover.size (d (atRoot i)) (allowance a i) ≤ dimension i ∧
      Flagged i a (d (atRoot i)) (P.eval i) (J.eval i) (ε i) (F i)) : Secure fresh F := by
  refine family d hd hl (pieces a) P J 1 ε (fun _ ↦ 0) hn he ?_ F ?_
  · simp only [ENNReal.ofReal_zero]
    intro b
    simp only [mul_zero]
    exact tendsto_const_nhds
  filter_upwards [h] with i hi
  obtain ⟨hs,I,hI,w,f,hw,ht,hf,hx⟩ := hi
  rw [Polynomial.eval_one]
  refine mixture i _ w f hw ht ?_ hx
  intro j
  obtain ⟨hc,H,hg,hr,hh⟩ := hf j
  exact ⟨_,pieces_bound i a,of_few i P J a hs H _ hc hg hr hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseSelect
