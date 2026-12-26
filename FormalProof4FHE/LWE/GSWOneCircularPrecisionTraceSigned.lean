import FormalProof4FHE.LWE.GSWOneCircularPrecisionTracePartition

/-! # Security for signed approximations by adaptive observers -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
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
open Tangent.Clique.Direct.Reorder.Block.Fixed

open Switch.Slice (whole)
open PrecisionBudget (limit)
open NativeParity (offset)
open NativePatch (patch)

open PrecisionMass (Parts)
open PrecisionGates (Positions atPair heavy Avoids active_tag)
open NativeParity (accept)
open NativeLibrary (Free Sparse first library first_free)
open DigitSchedule (Cheap keep keep_size gates pieces partition pieces_bound)

/-! ## Signed approximation by observers with adaptive records -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

local notation "Fn" => StoredParity.Circuit.View k → Bool

/-- A signed approximation by adaptive observers. Only the decisions and
one Boolean flag per pair have to fit the circuit bounds. -/
def Expansion (d n r m : ℕ) (F : ViewObserver k) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (f : I → (Fn)),
    (∑ i, |w i|) ≤ m ∧
    (∀ i, Builds S {f i} n ∧ ∃ V, Follows k (f i) V ∧
      (∀ x, f i x = true → Sparse d (marks k V x)) ∧ Cheap k (marks k V) r) ∧
    ∀ X, |Sketch.accept (F X) - ∑ i, w i * Sketch.accept (pure (f i X))| ≤ ε

theorem mixture (d n r : ℕ) (F : ViewObserver k) {I : Type} [Fintype I] (w : I → ℝ)
    (f : I → (Fn)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (h : ∀ i, Builds S {f i} n ∧ ∃ V, Follows k (f i) V ∧
      (∀ x, f i x = true → Sparse d (marks k V x)) ∧ Cheap k (marks k V) r)
    (he : ∀ X, Sketch.accept (F X) = ∑ i, w i * Sketch.accept (pure (f i X))) :
    Expansion k d n r 1 F 0 := by
  refine ⟨I,inferInstance,w,f,?_,h,?_⟩
  · simp only [abs_of_nonneg (hw _),hs,Nat.cast_one,le_refl]
  simp only [he,sub_self,abs_zero,le_refl,implies_true]

theorem pure_total {d n r : ℕ} {f : Fn} (hf : Builds S {f} n)
    (V : view → VSet) (hu : Follows k f V) (hb : 0 < B)
    (hs : ∀ x, f x = true → 2 * (V x).card * d.choose 2 ≤ Nat.choose N 2 * B)
    (hr : Cheap k (marks k V) r) : Expansion k d n r 1 (tap f) 0 := by
  refine mixture k d n r _ (I := Unit) (fun _ ↦ 1) (fun _ ↦ f) (by simp) (by simp)
    (fun _ ↦ ⟨hf,V,hu,?_,hr⟩) (by simp)
  exact fun x h ↦ sparse_of_total k _ hb (hs x h)

theorem expand (hk : 48 ≤ k) (P J : Polynomial ℕ) {d m : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    {δ ε : ℝ} (hp : Price k (fresh k) d (Cost (gates P J)) 1 δ) (hδ : 0 ≤ δ)
    (F : ViewObserver k) (h : Expansion k d (P.eval k) (J.eval k) m F ε) :
    advantage g N pub (fresh k) F ≤
      m * (pieces.eval k * (PrecisionBudget.charge k + δ + δ)) + ε + ε := by
  obtain ⟨I,hI,w,f,hm,ht,he⟩ := h
  have ha : 0 ≤ ((pieces.eval k : ℕ) : ℝ) * (PrecisionBudget.charge k + δ + δ) := by
    unfold PrecisionBudget.charge NativeParity.bound NativeHalf.loss
    positivity
  refine combine k F w (fun i ↦ tap (f i)) hm ha ?_ he
  intro i
  obtain ⟨hc,V,hf,hs,hg⟩ := ht i
  exact finite k hk P J hd hn hp hδ hf hs hg hc

end

/-! ## The complete stored key under binary LWE with a selectable dimension -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (grows)
open DigitSlice (Observers Secure)

def Bounded (D : ℕ → ℕ) (F : Observers) :=
  ∃ (P J M : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Expansion i (D i) (P.eval i) (J.eval i) (M.eval i) (F i) (ε i)

theorem family (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hs : ∀ᶠ i in atTop, 2 ≤ d i)
    (hl : Hard d) (F : Observers) (h : Bounded (fun i ↦ d (atRoot i)) F) :
    Secure fresh F := by
  obtain ⟨P,J,M,ε,hε,ht⟩ := h
  obtain ⟨δ,hδ,hu⟩ := NativeScale.pricing d hd hl (queryPoly (gates P J)) 1
  have he := scaled M (scaled pieces (negligible_ofReal_add
    (negligible_ofReal_add PrecisionBudget.charge_small hδ) hδ))
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add he hε) hε)
  filter_upwards [ht,grows.eventually hs,hu,NativePatch.fits,eventually_ge_atTop 48]
    with i hi hn hv hf hk
  rw [Polynomial.eval_one] at hv
  have hx : d (atRoot i) ≤ dimension i := by
    unfold NativePatch.size at hf
    exact (hd _).trans (by omega)
  exact ENNReal.ofReal_le_ofReal (expand i hk P J hn hx hv.2 hv.1 _ hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
