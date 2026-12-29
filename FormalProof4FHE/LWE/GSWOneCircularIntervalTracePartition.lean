import FormalProof4FHE.LWE.GSWOneCircularIntervalFifteenSecurity
import FormalProof4FHE.LWE.GSWOneCircularPrecisionTraceBudget

/-! # Adaptive accepting paths for interval-noise GSW keys -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalTrace
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open NativeBlock (Price shortfall)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open NativeParity (offset)
open NativePatch (patch)

open PrecisionGates (Positions Avoids)
open NativeLibrary (Sparse library)
open DigitSchedule (Cheap keep keep_size gates pieces partition pieces_bound)

open IntervalFifteen (restoration restoration_small)
open PrecisionTrace (Follows marks path parts follows_keep safe_keep Expansion Bounded)
open IntervalCover (noise radiusAt)
open NativeInterior (outside outside_offset)
open IntervalDepth (law)
open NativeParity (offset_run)
open NativePublic (run)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open DigitSlice (Observers Secure)
open PrecisionBudget (span)

/-! ## Adaptive mask reads inside a fixed set on an accepting path -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "q" => modulus k
local notation "Cells" => Finset (Fin (dimension k))
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "R" => radiusAt k
local notation "t" => retries k
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

local notation "µ" => noise k
local notation "offer" => ViewObserver k

variable {f : StoredParity.Circuit.View k → Bool}
  {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}

theorem error_eq (A : Cells) (F : offer) :
    IntervalDepth.error k µ (fun _ ↦ A) F =
      𝔼 s, |run µ s (patch k A (binaryEmbed s)) (PrecisionGates.projected k (fun _ ↦ A) F s) -
        run µ s 0 (PrecisionGates.projected k (fun _ ↦ A) F s)| := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [law,law,offset_run,offset_run µ s (outside k (fun _ ↦ A) s),outside_offset,
    offset_run µ s (patch k A (binaryEmbed s))]
  simp only [run,PrecisionGates.projected,NativePublic.shift,add_zero,add_assoc,Prod.mk_add_mk]
  rw [add_comm (offset s (outside k (fun _ ↦ A) s))]

theorem internal (hk : 48 ≤ k) (A : Cells) (hf : Follows k f V)
    (ha : ∀ x, f x = true → Avoids k A (V x)) :
    IntervalDepth.error k µ (fun _ ↦ A) (tap f) ≤ restoration k := by
  rw [error_eq]
  have hq : q = 2^W := by unfold modulus; rfl
  have hl := PrecisionBudget.span_lt k
  refine PrecisionSeries.many (PrecisionSeries.signed (k := k)
    (b := PrecisionBudget.quota k) (d := W) hq hl) R t hq (Nat.zero_lt_of_lt hl)
    (PrecisionSeries.fits k hk) (fun s ↦ patch k A (binaryEmbed s))
    (PrecisionGates.projected k (fun _ ↦ A) (tap f)) ?_
  intro s _ c hc
  exact PrecisionSeries.shift (parts (path k A hf ha s c hc)) _

theorem fixed (hk : 48 ≤ k) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k µ d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (A : Cells) (hd : d ≤ A.card) (hf : Follows k f V)
    (ha : ∀ x, f x = true → Avoids k A (V x)) (hc : Mixture S (tap f) (P.eval k)) :
    advantage g N pub µ (tap f) ≤ restoration k + δ + δ := by
  have hu := IntervalDepth.compare_key k µ P hp hδ _ hc (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k d A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add (internal k hk A hf ha) le_rfl) le_rfl)

end

/-! ## Choosing an available set from the observed mask positions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

local notation "µ" => noise k
local notation "offer" => ViewObserver k

variable {f : StoredParity.Circuit.View k → Bool}
  {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}

theorem combine {I : Type} [Fintype I] {m a ε : ℝ} (F : offer) (p : I → ℝ) (G : I → offer)
    (hu : (∑ i, |p i|) ≤ m) (ha : 0 ≤ a)
    (ht : ∀ i, advantage g N pub µ (G i) ≤ a)
    (he : ∀ x, |Sketch.accept (F x) - ∑ i, p i * Sketch.accept (G i x)| ≤ ε) :
    advantage g N pub µ F ≤ m*a + ε + ε := by
  let X := GSWOneCircular.real g N pub µ
  let Y := GSWOneCircular.zero g N pub µ
  exact DigitBlock.combine p (fun i ↦ score X (G i)) (fun i ↦ score Y (G i)) hu ha ht
    (DigitBlock.linear X F p G he) (DigitBlock.linear Y F p G he)

theorem finite (hk : 48 ≤ k) (P J : Polynomial ℕ) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    {δ : ℝ} (hp : Price k µ d (Cost (gates P J)) 1 δ) (hδ : 0 ≤ δ)
    (hf : Follows k f V) (hs : ∀ x, f x = true → Sparse d (marks k V x))
    (hg : Cheap k (marks k V) (J.eval k)) (hc : Builds S {f} (P.eval k)) :
    advantage g N pub µ (tap f) ≤
      pieces.eval k * (restoration k + δ + δ) := by
  obtain ⟨L,hL,hl⟩ := library hd hn
  let G (i : Idx) : offer := tap (keep k L (marks k V) f i)
  let p (_ : Idx) : ℝ := 1
  have he (x : view) :
      |Sketch.accept (pure (f x)) - ∑ i, p i * Sketch.accept (G i x)| ≤ 0 := by
    simp only [p,G,one_mul,partition,sub_self,abs_zero,le_refl]
  have hu : ∑ i, |p i| ≤ ((pieces.eval k : ℕ) : ℝ) := by
    simpa [p] using (Nat.cast_le (α := ℝ)).mpr (pieces_bound k)
  have ha : 0 ≤ restoration k + δ + δ := by
    unfold restoration NativeParity.bound NativeHalf.loss
    positivity
  have ht (i : Idx) : advantage g N pub µ (G i) ≤ restoration k + δ + δ :=
    fixed k hk _ hp hδ (L i) (hL i).ge (follows_keep k L i hf) (safe_keep k L i hl hs)
      (keep_size k L _ P J hg f hc i)
  have hh := combine k (tap f) p G hu ha ht he
  rw [add_zero,add_zero] at hh
  exact hh

theorem expand (hk : 48 ≤ k) (P J : Polynomial ℕ) {d m : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    {δ ε : ℝ} (hp : Price k µ d (Cost (gates P J)) 1 δ) (hδ : 0 ≤ δ)
    (F : ViewObserver k) (h : Expansion k d (P.eval k) (J.eval k) m F ε) :
    advantage g N pub µ F ≤
      m * (pieces.eval k * (restoration k + δ + δ)) + ε + ε := by
  obtain ⟨I,hI,w,f,hm,ht,he⟩ := h
  have ha : 0 ≤ ((pieces.eval k : ℕ) : ℝ) * (restoration k + δ + δ) := by
    unfold restoration NativeParity.bound NativeHalf.loss
    positivity
  refine combine k F w (fun i ↦ tap (f i)) hm ha ?_ he
  intro i
  obtain ⟨hc,V,hf,hs,hg⟩ := ht i
  exact finite k hk P J hd hn hp hδ hf hs hg hc

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalTrace
