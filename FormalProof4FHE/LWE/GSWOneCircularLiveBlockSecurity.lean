import FormalProof4FHE.LWE.GSWOneCircularLiveGatesCircuit
import FormalProof4FHE.LWE.GSWOneCircularSparseLiftSecurity

/-! # A shorter LWE batch at the original gate cap -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiveBlock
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
open Switch.Slice.Partial.Graph.Gates (determines)
open LiftAccess (tag)
open LiveColumns (live ones)
open FixedInputs (Saves)
open ColumnInsert (fill)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
local notation "I" => Fin (publicSamples k) → Bool
variable {w ρ d t n b a j : ℕ} {ε : ℝ}
local notation "u" => (2^(width k-w) : ℕ)
local notation "v" => (2^w : ℕ)
local notation "Exterior" => Masks v (N-d) (M+C)
local notation "Seed" => FreshLift.Coins u N M C (wideRadius k) (I)
local notation "Layout" => (Fin d ⊕ Fin (N-d) ≃ Fin N)
local notation "η" => UniformInterval.draw v ρ
local notation "trial" => Tangent.Twin.fixed η (M+C)
local notation "ColTable" => Fin (M+C) → Fin d → ZMod (2^w)
local notation "From" => BatchTranscript (ZMod v) d t
local notation "SourceLaw" => LearningWithErrors.distr (binary d t η)
local notation "Reads" => Finset ((Input) → Bool)
local notation "Signal" => Input → Bool
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)

/-! ## Shortening the batch and paying for the simulator on each block -/

/-- The lower bound on true exterior bits pays for the additions.
The upper bound on the number of columns follows from the same count. -/
structure Enough (w b a t : ℕ) : Prop where
  gates : 8*w+5 ≤ a
  columns : b+4 < a*(t+1)

theorem installed (h : Fits k w ρ) (hl : Ordinary d t w ρ b ε) (hc : Enough w b a t)
    (f : Signal) (V : Reads) (hv : (↑V : Signals (Input)) ⊆ PublicChallenge.inputs k)
    (hd : determines V {f}) (hs : Saves V {f} (b+3))
    (e : Layout) (x : Bits (N-d)) (hx : a ≤ (ones x).card)
    (z : Obs) (hz : Sparse (keyOffset k z)) :
    |(𝔼 i, score (trial (join e Bool (i,x))) (probe k w f z)) -
        score (LiftView.target k) (pureD f)| ≤ ε := by
  let H := live x (tag k e) V
  have ht : H.card ≤ t := LiveColumns.capacity x _ _ hs hx hc.columns
  let p : ↥H ↪ Fin t := (H.orderIsoOfFin rfl).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb ht)
  let F := pad e x (probe k w f z)
  have hf : MaskRefresh.Stable H F :=
    MaskRefresh.stable e x (MaskRefresh.free x (tag k e) V) _
      (LiftAccess.respects k u (wideRadius k) e V hv hd z)
  have hh : |score SourceLaw (ColumnInsert.run p F) -
      score ($ᵗ From) (ColumnInsert.run p F)| ≤ ε := by
    let D : ProbComp (ColTable × Exterior × Seed) := do
      let U ← $ᵗ (ColTable)
      let B ← $ᵗ Exterior
      let Z ← $ᵗ Seed
      pure (U,B,Z)
    let G (y : ColTable × Exterior × Seed) :=
      f ∘ showPair k e x y.2.1 z y.2.2 ∘ fill p y.1
    refine SharedReads.coins D _ (fun y ↦ pureD (G y)) _ _ ?_ ?_
    · intro X
      simp only [D,bind_assoc,LawfulMonad.pure_bind]
      rfl
    · intro y
      rw [← BlockLWE.comparison]
      exact hl _ (LiveGates.compile k rfl rfl (LiftBlock.factor k h)
        (Nat.sub_add_cancel h.width_le).symm e x y.2.1 z y.2.2 V hv hs
        (hc.gates.trans hx) hz p y.1)
  rw [← BlockLWE.comparison,ColumnInsert.advantage p ρ F hf,BlockLWE.comparison] at hh
  unfold F at hh
  rw [BlockLWE.average,← pad_fair,LiftBlock.ideal k h] at hh
  simpa only [pad_real] using hh

/-! ## Averaging all exterior bits, including the exceptional choices -/

theorem nonneg (hl : Ordinary d t w ρ b ε) : 0 ≤ ε := by
  have hh := hl _ ((Builds.constant _ false).budget (Nat.zero_le _))
  rw [BlockLWE.comparison] at hh
  exact (abs_nonneg _).trans hh

theorem bounds {X : Type} (P : ProbComp X) (F : X → ProbComp Bool) :
    0 ≤ score P F ∧ score P F ≤ 1 := by
  exact ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans
    ENNReal.toReal_one.le⟩

theorem translate (h : Fits k w ρ) (hl : Ordinary d t w ρ b ε) (hc : Enough w b a t)
    (hj : a*j ≤ N-d) (f : Signal) (hf : Builds (PublicChallenge.inputs k) {f} (b+3))
    (T : Finset (Fin N)) (ht : d ≤ T.card) (Z : Move)
    (hp : ∀ s, Plain k (Z s)) (hs : ∀ s, Sparse (keyOffset k (Z s)))
    (hz : ∀ s y, Apart T s y → Z y = Z s) :
    |(𝔼 s, value k Z s f) - score (LiftView.target k) (pureD f)| ≤
      slack k w ρ + (ε + (a:ℝ)/2^j) := by
  obtain ⟨V,hv,hd,hr⟩ := FixedInputs.extract hf {f} (by simp)
  let J (s : Ks) := score (trial s) (probe k w f (Z s))
  refine (abs_sub_le _ (𝔼 s, J s) _).trans (add_le_add ?_ ?_)
  · rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun s _ ↦
      LiftBlock.real k h Z s (hp s) f)
  let e := Interaction.layout ht
  rw [BlockLWE.split e J,← expect_const (ι := Bits (N-d)) univ_nonempty
    (score (LiftView.target k) (pureD f)),← expect_sub_distrib]
  refine LiveColumns.average hj _ (nonneg hl) ?_ ?_
  · intro x
    have h₁ (s : Ks) : 0 ≤ J s ∧ J s ≤ 1 := bounds _ _
    have hl' : 0 ≤ 𝔼 i, J (join e Bool (i,x)) := expect_nonneg fun _ _ ↦ (h₁ _).1
    have hu : (𝔼 i, J (join e Bool (i,x))) ≤ 1 := expect_le univ_nonempty fun _ _ ↦ (h₁ _).2
    obtain ⟨hy,hz'⟩ := bounds (LiftView.target k) (pureD f)
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ hy).trans hu,(sub_le_self _ hl').trans hz'⟩
  intro x hx
  let base := join e Bool ((fun _ ↦ false),x)
  have he (i : Bits d) : Z (join e Bool (i,x)) = Z base :=
    hz _ _ (SparseLift.restricted k T ht _ _ _)
  simp only [J,he]
  exact installed k h hl hc f V hv hd hr e x hx (Z base) (hs base)

/-! ## Comparing the actual stored rows and both candidates -/

theorem read (h : Fits k w ρ) (hl : Ordinary d t w ρ b ε) (hc : Enough w b a t)
    (hj : a*j ≤ N-d)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} (b+3))
    (A : Finset (Fin N)) (V : Entries N) (hd : d ≤ A.card) (ha : NativeInterior.Avoids k A V)
    (hu : ∀ a : Tape, uses g pub (f ∘ candidates k a) V) :
    |score (feed k realView) (pureD f) - score (LiftView.target k) (pureD f)| ≤
      loss k + (slack k w ρ + (ε + (a:ℝ)/2^j)) := by
  let T : Ks → Finset (Fin N) := fun _ ↦ A
  have ht := translate k h hl hc hj f hf A hd (outside k T) (LiftView.plain_outside k A)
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

end FormalProof4FHE.LWE.GSWOneCircular.LiveBlock
