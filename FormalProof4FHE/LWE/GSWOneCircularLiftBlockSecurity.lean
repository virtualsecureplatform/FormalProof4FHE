import FormalProof4FHE.LWE.GSWOneCircularLiftGatesBound

/-! # Security of the translated view from one short binary LWE batch -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftBlock
open OracleComp
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView
open Extrapolate (score)
open GSWAccumulator GSWMasking
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Finset
open NativeBlock (Apart)
open Restriction (join Masks)
open IntervalDepth (law)
open PublicChallenge (levels candidates)
open LiftView (select couple Plain)
open LiftGates (bill showPair)
open BlockLWE (pad pad_real pad_fair)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "pub" => publicSamples k
local notation "Obs" => HelperEntropy.Observation k
local notation "R" => ZMod (modulus k)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "Extra" => BatchTranscript R (dimension k) ((dimension k+1) * levels k)
variable {w ρ d t n : ℕ} {ε : ℝ}
local notation "u" => (2^(width k-w) : ℕ)
local notation "v" => (2^w : ℕ)
local notation "Full" => BatchTranscript (ZMod v) N (M+C)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "η" => UniformInterval.draw v ρ
local notation "trial" => Tangent.Twin.fixed η (M+C)
local notation "I" => Fin (publicSamples k) → Bool
local notation "Sample" => BatchTranscript (ZMod v) d (M+C)
local notation "Exterior" => Masks v (N-d) (M+C)
local notation "Seed" => FreshLift.Coins u N M C (wideRadius k) (I)
local notation "Layout" => (Fin d ⊕ Fin (N-d) ≃ Fin N)
local notation "smallLaw" => LearningWithErrors.distr (binary d (M+C) η)

/-! ## The short LWE assumption and its uniform side -/

/-- One ordinary binary LWE table. The inputs to its observer are the
mask and the response, with no exterior bits, public key or hints. -/
def Ordinary (d samples w ρ work : ℕ) (ε : ℝ) :=
  ∀ f : BatchTranscript (ZMod (2^w)) d samples → Bool,
    Builds (batch (2^w) d samples w) {f} work →
    LearningWithErrors.realAdvantage
      (binary d samples (UniformInterval.draw (2^w) ρ)) (pureD f) ≤ ε

structure Fits (w ρ : ℕ) : Prop where
  width_le : w ≤ W
  interval : 2*wideRadius k+1 ≤ q
  carry : 2*((M+1)*SplitLift.limit N (2^(W-w)) ρ) ≤ wideRadius k

theorem factor (h : Fits k w ρ) : q = u*v := by
  rw [← pow_add, Nat.sub_add_cancel h.width_le]
  unfold modulus
  rfl

noncomputable def slack (w ρ : ℕ) :=
  PublicSubset.cost q (wideRadius k) M N C (SplitLift.limit N (2^(W-w)) ρ)
    (2^pub) (retries k)

def test (f : Input → Bool) (z X : Obs) (Y : Extra) : ProbComp Bool :=
  pure (f (couple k z X Y))

def probe (w : ℕ) (f : Input → Bool) (z : Obs)
    (X : BatchTranscript (ZMod (2^w)) N (M+C)) : ProbComp Bool :=
  FreshLift.run (2^(W-w)) (wideRadius k) (select k) (test k f z) X

theorem ideal (h : Fits k w ρ) (f : Input → Bool) (z : Obs) :
    score ($ᵗ Full) (probe k w f z) = score (LiftView.target k) (pureD f) :=
  (FreshLift.ideal (factor k h) (wideRadius k) (select k) (test k f z)).trans
    (LiftView.target_score k (pureD f) z)

/-! ## Comparing the original game to the simulator at each fixed secret -/

/-- A fixed secret, averaging over the very same selector tape as
the real public encryption. -/
noncomputable def value (Z : Move) (s : Ks) (f : Input → Bool) :=
  𝔼 a : Tape, law k (fresh k) Z s (pureD (f ∘ candidates k a))

theorem original (Z : Move) (s : Ks) (hz : Plain k (Z s)) (f : Input → Bool) :
    value k Z s f =
      score (Tangent.Twin.fixed (fresh k) M s) (FreshLift.actual (select k) (test k f (Z s))) := by
  unfold score FreshLift.actual test
  simp only [LiftView.original k _ _ hz]
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem real (h : Fits k w ρ) (Z : Move) (s : Ks) (hz : Plain k (Z s)) (f : Input → Bool) :
    |value k Z s f - score (trial s) (probe k w f (Z s))| ≤ slack k w ρ := by
  rw [original k Z s hz]
  have hh := FreshLift.real (factor k h) h.interval h.carry (retries k)
    (select k) (LiftView.injective k) (test k f (Z s)) s
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hh
  exact hh

/-! ## One ordinary binary LWE test on each block -/

/-- Fix the independent masks and all simulator coins before charging
gates. The signed difference is averaged over a uniform block secret. -/
theorem installed (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (e : Layout) (b : Bits (N-d)) (z : Obs) :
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
      simp only [D, bind_assoc, LawfulMonad.pure_bind]
      rfl
    · intro a
      rw [← BlockLWE.comparison]
      exact hl _ (LiftGates.compile k rfl rfl (factor k h)
        (Nat.sub_add_cancel h.width_le).symm e b a.1 z a.2 hf)
  unfold F at hh
  rw [BlockLWE.average, ← pad_fair, ideal k h] at hh
  simpa only [pad_real] using hh

/-! ## Averaging over the secret entries left uniform -/

theorem on_block (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (e : Layout) (b : Bits (N-d)) (Z : Move) (z : Obs) (hp : ∀ s, Plain k (Z s))
    (hz : ∀ a, Z (join e Bool (a,b)) = z) :
    |(𝔼 a, value k Z (join e Bool (a,b)) f) - score (LiftView.target k) (pureD f)| ≤
      slack k w ρ + ε := by
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (installed k h hl f hf e b z))
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
  simpa only [hz] using real k h Z (join e Bool (a,b)) (hp _) f

/-- The same block of secret bits is available for every selector
tape. After conditioning on the exterior coordinates, the whole
translation is constant over the remaining uniform secret. -/
theorem translate (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (T : Finset (Fin N)) (ht : d ≤ T.card) (Z : Move) (hp : ∀ s, Plain k (Z s))
    (hz : ∀ s a, Apart T s a → Z a = Z s) :
    |(𝔼 s, value k Z s f) - score (LiftView.target k) (pureD f)| ≤ slack k w ρ + ε := by
  rw [NativeBlock.cell_mean (fun _ ↦ T) (fun _ _ _ ↦ rfl) (fun s ↦ value k Z s f),
    ← expect_const (ι := Ks) univ_nonempty (score (LiftView.target k) (pureD f)),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun s _ ↦ ?_)
  rw [NativeBlock.average_cell ht s (fun a ↦ value k Z a f),
    ← expect_const (ι := Bits (N-d)) univ_nonempty (score (LiftView.target k) (pureD f)),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
  exact on_block k h hl f hf (Interaction.layout ht) (NativeBlock.exterior ht s b) Z (Z s) hp
    (fun a ↦ hz _ _ (NativeBlock.cell_kept ht s a b))

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftBlock
