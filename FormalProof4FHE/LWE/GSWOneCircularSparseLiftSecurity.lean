import FormalProof4FHE.LWE.GSWOneCircularSparseShiftCircuit

/-! # Short LWE comparison with sparse translations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseLift
open OracleComp
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Switch.Slice.Partial.Graph.Gates.Unread (loss Entries uses)
open Finset
open NativeBlock (Apart)
open Restriction (join Masks)
open IntervalDepth (real_law)
open NativeInterior (outside outside_fixed)
open PublicChallenge (levels candidates feed)
open LiftView (Plain)
open LiftGates (showPair)
open SparseShift (keyOffset)
open ShiftWords (Sparse)
open LiftBlock (Fits Ordinary probe slack value)
open BlockLWE (pad pad_real pad_fair)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "I" => Fin (publicSamples k) → Bool
variable {w ρ d t n : ℕ} {ε : ℝ}
local notation "u" => (2^(width k-w) : ℕ)
local notation "v" => (2^w : ℕ)
local notation "Sample" => BatchTranscript (ZMod v) d (M+C)
local notation "Exterior" => Masks v (N-d) (M+C)
local notation "Seed" => FreshLift.Coins u N M C (wideRadius k) (I)
local notation "Layout" => (Fin d ⊕ Fin (N-d) ≃ Fin N)
local notation "η" => UniformInterval.draw v ρ
local notation "trial" => Tangent.Twin.fixed η (M+C)
local notation "smallLaw" => LearningWithErrors.distr (binary d (M+C) η)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)

/-! ## Conditioning on a shared exterior with sparse shifts -/

theorem restricted (T : Finset (Fin N)) (ht : d ≤ T.card) (a a' : Bits d) (b : Bits (N-d)) :
    Apart T (join (Interaction.layout ht) Bool (a,b))
      (join (Interaction.layout ht) Bool (a',b)) := by
  intro i hi
  obtain ⟨t,rfl⟩ := (Interaction.layout ht).surjective i
  cases t with
  | inl j =>
    exact False.elim (hi (Interaction.inside_sub ht
      (((Interaction.inside ht).orderIsoOfFin (Interaction.inside_card ht)) j).property))
  | inr j => simp [Restriction.join]

theorem installed (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (SparseShift.cost k w+n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (e : Layout) (b : Bits (N-d)) (z : Obs) (hz : Sparse (keyOffset k z)) :
    |(𝔼 a, score (trial (join e Bool (a,b))) (probe k w f z)) -
        score (LiftView.target k) (pureD f)| ≤ ε := by
  let F := pad e b (probe k w f z)
  have hh : |score smallLaw F - score ($ᵗ Sample) F| ≤ ε := by
    let D : ProbComp (Exterior × Seed) := do
      let B ← $ᵗ Exterior
      let Z ← $ᵗ Seed
      pure (B,Z)
    let G (a : Exterior × Seed) := f ∘ showPair k e b a.1 z a.2
    refine SharedReads.coins D F (fun a ↦ pureD (G a)) _ _ ?_ ?_
    · intro X
      simp only [D,bind_assoc,LawfulMonad.pure_bind]
      rfl
    · intro a
      rw [← BlockLWE.comparison]
      exact hl _ (SparseShift.compile k rfl rfl (LiftBlock.factor k h)
        (Nat.sub_add_cancel h.width_le).symm e b a.1 z a.2 hz hf)
  unfold F at hh
  rw [BlockLWE.average,← pad_fair,LiftBlock.ideal k h] at hh
  simpa only [pad_real] using hh

/-! ## Joint security with a single charge for all input words -/

/-- Only the randomness of a uniform block is needed. Its exterior
is fixed before any circuit is applied to an ordinary LWE input. -/
theorem translate (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (SparseShift.cost k w+n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (T : Finset (Fin N)) (ht : d ≤ T.card) (Z : Move)
    (hp : ∀ s, Plain k (Z s)) (hs : ∀ s, Sparse (keyOffset k (Z s)))
    (hz : ∀ s a, Apart T s a → Z a = Z s) :
    |(𝔼 s, value k Z s f) - score (LiftView.target k) (pureD f)| ≤ slack k w ρ + ε := by
  let J (s : Ks) := score (trial s) (probe k w f (Z s))
  refine (abs_sub_le _ (𝔼 s, J s) _).trans (add_le_add ?_ ?_)
  · rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun s _ ↦
      LiftBlock.real k h Z s (hp s) f)
  let e := Interaction.layout ht
  rw [BlockLWE.split e J,← expect_const (ι := Bits (N-d)) univ_nonempty
    (score (LiftView.target k) (pureD f)),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
  let base := join e Bool ((fun _ ↦ false),b)
  have he (a : Bits d) : Z (join e Bool (a,b)) = Z base :=
    hz _ _ (restricted k T ht _ _ _)
  simp only [J,he]
  exact installed k h hl f hf e b (Z base) (hs _)

theorem read (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (SparseShift.cost k w+n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (A : Finset (Fin N)) (V : Entries N) (hd : d ≤ A.card) (ha : NativeInterior.Avoids k A V)
    (hu : ∀ a : Tape, uses g pub (f ∘ candidates k a) V) :
    |score (feed k realView) (pureD f) - score (LiftView.target k) (pureD f)| ≤
      loss k + (slack k w ρ + ε) := by
  let T : Ks → Finset (Fin N) := fun _ ↦ A
  have ht := translate k h hl f hf A hd (outside k T) (LiftView.plain_outside k A)
    (SparseShift.key k A)
    (outside_fixed k T (fun _ _ _ ↦ rfl))
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ht)
  rw [PublicChallenge.average]
  unfold value
  rw [expect_comm (ι := Ks) (κ := Tape),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
  rw [real_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans
    (IntervalDepth.reading_bound k (fresh k) T V (fun _ ↦ ha) _ (hu a))

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseLift
