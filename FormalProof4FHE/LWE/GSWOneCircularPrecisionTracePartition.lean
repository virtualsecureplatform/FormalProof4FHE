import FormalProof4FHE.LWE.GSWOneCircularPrecisionTracePaths

/-! # Circular security after choosing a block from an accepting path -/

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

/-! ## A computational comparison on each event of the block partition -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "q" => modulus k
local notation "Cells" => Finset (Fin (dimension k))
local notation "view" => StoredParity.Circuit.View k
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "R" => wideRadius k
local notation "t" => retries k
local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "Book" => Fin (Nat.choose (dimension k) 2 + 1) → Finset (Fin (dimension k))
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

variable {f : StoredParity.Circuit.View k → Bool}
  {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}

theorem internal (hk : 48 ≤ k) (A : Cells) (hf : Follows k f V)
    (ha : ∀ x, f x = true → Avoids k A (V x)) :
    NativeInterior.error k (fun _ ↦ A) (tap f) ≤ PrecisionBudget.charge k := by
  rw [PrecisionGates.error_eq]
  have hq : q = 2^W := by unfold modulus; rfl
  have hl := PrecisionBudget.span_lt k
  refine PrecisionSeries.many (PrecisionSeries.signed (k := k)
    (b := PrecisionBudget.quota k) (d := W) hq hl) R t hq (Nat.zero_lt_of_lt hl)
    (PrecisionSeries.fits k hk) (fun s ↦ patch k A (binaryEmbed s))
    (PrecisionGates.projected k (fun _ ↦ A) (tap f)) ?_
  intro s _ c hc
  exact PrecisionSeries.shift (parts (path k A hf ha s c hc)) _

theorem fixed (hk : 48 ≤ k) (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) d (Cost P) 1 δ) (hδ : 0 ≤ δ)
    (A : Cells) (hd : d ≤ A.card) (hf : Follows k f V)
    (ha : ∀ x, f x = true → Avoids k A (V x)) (hc : Mixture S (tap f) (P.eval k)) :
    advantage g N pub (fresh k) (tap f) ≤ PrecisionBudget.charge k + δ + δ := by
  have hu := NativeSize.comparison k P hp hδ _ hc (fun _ ↦ A) (fun _ _ _ ↦ rfl)
  have hz : shortfall k d A = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hu
  exact hu.trans (add_le_add (add_le_add (internal k hk A hf ha) le_rfl) le_rfl)

def marks (V : view → VSet) (x : view) := heavy (V x) B

theorem follows_keep (L : Book) (i : Idx) (hf : Follows k f V) :
    Follows k (keep k L (marks k V) f i) V := by
  intro c u z hc X Y hx hy ht hr
  obtain ⟨hx',he⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hh,hv⟩ := hf c u z hc X Y hx' hy ht hr
  have hm : marks k V (save X) = marks k V (save Y) := congrArg (fun T ↦ heavy T B) hv
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hh,hm ▸ he⟩,hv⟩

theorem safe_keep {d : ℕ} (L : Book) (i : Idx)
    (hl : ∀ G, Sparse d G → ∃ a, Free (L a) G)
    (hs : ∀ x, f x = true → Sparse d (marks k V x)) :
    ∀ x, keep k L (marks k V) f i x = true → Avoids k (L i) (V x) := by
  intro x h
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2 ▸ first_free L _ (hl _ (hs x h.1))

end

/-! ## Combining the events selected by the graph of heavy pairs -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "VSet" => Positions (dimension k) (width k)
local notation "B" => PrecisionBudget.limit k
local notation "tap" F:arg => fun x ↦ (pure (F x) : ProbComp Bool)
local notation "Idx" => Fin (Nat.choose (dimension k) 2 + 1)
local notation "S" => StoredParity.Circuit.wires k
local notation "Cost" P:arg => Polynomial.eval k (queryPoly P)

variable {f : StoredParity.Circuit.View k → Bool}
  {V : StoredParity.Circuit.View k → Positions (dimension k) (width k)}

theorem combine {I : Type} [Fintype I] {m a ε : ℝ} (F : offer) (p : I → ℝ) (G : I → offer)
    (hu : (∑ i, |p i|) ≤ m) (ha : 0 ≤ a)
    (ht : ∀ i, advantage g N pub (fresh k) (G i) ≤ a)
    (he : ∀ x, |Sketch.accept (F x) - ∑ i, p i * Sketch.accept (G i x)| ≤ ε) :
    advantage g N pub (fresh k) F ≤ m*a + ε + ε := by
  let X := GSWOneCircular.real g N pub (fresh k)
  let Y := GSWOneCircular.zero g N pub (fresh k)
  exact DigitBlock.combine p (fun i ↦ score X (G i)) (fun i ↦ score Y (G i)) hu ha ht
    (DigitBlock.linear X F p G he) (DigitBlock.linear Y F p G he)

theorem finite (hk : 48 ≤ k) (P J : Polynomial ℕ) {d : ℕ} (hd : 2 ≤ d) (hn : d ≤ N)
    {δ : ℝ} (hp : Price k (fresh k) d (Cost (gates P J)) 1 δ) (hδ : 0 ≤ δ)
    (hf : Follows k f V) (hs : ∀ x, f x = true → Sparse d (marks k V x))
    (hg : Cheap k (marks k V) (J.eval k)) (hc : Builds S {f} (P.eval k)) :
    advantage g N pub (fresh k) (tap f) ≤
      pieces.eval k * (PrecisionBudget.charge k + δ + δ) := by
  obtain ⟨L,hL,hl⟩ := library hd hn
  let G (i : Idx) : offer := tap (keep k L (marks k V) f i)
  let p (_ : Idx) : ℝ := 1
  have he (x : view) :
      |Sketch.accept (pure (f x)) - ∑ i, p i * Sketch.accept (G i x)| ≤ 0 := by
    simp only [p,G,one_mul,partition,sub_self,abs_zero,le_refl]
  have hu : ∑ i, |p i| ≤ ((pieces.eval k : ℕ) : ℝ) := by
    simpa [p] using (Nat.cast_le (α := ℝ)).mpr (pieces_bound k)
  have ha : 0 ≤ PrecisionBudget.charge k + δ + δ := by
    unfold PrecisionBudget.charge NativeParity.bound NativeHalf.loss
    positivity
  have ht (i : Idx) : advantage g N pub (fresh k) (G i) ≤ PrecisionBudget.charge k + δ + δ :=
    fixed k hk _ hp hδ (L i) (hL i).ge (follows_keep k L i hf) (safe_keep k L i hl hs)
      (keep_size k L _ P J hg f hc i)
  have hh := combine k (tap f) p G hu ha ht he
  rw [add_zero,add_zero] at hh
  exact hh

theorem sparse_of_total {d : ℕ} (V : VSet) (hb : 0 < B)
    (h : 2 * V.card * d.choose 2 ≤ Nat.choose N 2 * B) :
    Sparse d (heavy V B) := by
  apply le_of_mul_le_mul_right _ hb
  calc
    _ = 2 * ((heavy V B).card * B) * d.choose 2 := by ring
    _ ≤ 2 * V.card * d.choose 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (PrecisionGates.count_heavy V B))
    _ ≤ _ := h

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionTrace
