import FormalProof4FHE.LWE.GSWOneCircularLiftBlockSecurity

/-! # The operational and stored-key games from short binary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiftGame
open OracleComp
open scoped FormalProof4FHE
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking
open GSWQuadraticPreimageGSW (StoredAdversary)
open Switch.Slice.Partial.Graph.Gates.Unread (loss Entries uses)
open FiniteBlock (bias)
open Finset
open IntervalDepth (real_law zero_law)
open NativeInterior (outside outside_fixed)
open PublicChallenge (levels candidates post feed)
open LiftGates (bill)
open LiftBlock (Fits Ordinary slack value translate)
open TwoStage (outputs success)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Ks" => Bits (dimension k)
local notation "view" => StoredParity.Circuit.View k
local notation "Tape" => Coins (publicSamples k) ((dimension k+1) * (levels k))
local notation "CT" => StoredCiphertext (native k) (dimension k+1)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "M" => count k
local notation "C" => ((dimension k+1) * levels k)
variable {w ρ d t n b : ℕ} {ε : ℝ}
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (fresh k)
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (fresh k)

/-! ## Using one set of control entries for all challenge selectors -/

theorem read (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w n) ε)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} n)
    (A : Finset (Fin N)) (V : Entries N) (hd : d ≤ A.card) (ha : NativeInterior.Avoids k A V)
    (hu : ∀ a : Tape, uses g pub (f ∘ candidates k a) V) :
    |score (feed k realView) (pureD f) - score (LiftView.target k) (pureD f)| ≤
      loss k + (slack k w ρ + ε) := by
  let T : Ks → Finset (Fin N) := fun _ ↦ A
  have ht := translate k h hl f hf A hd (outside k T) (LiftView.plain_outside k A)
    (outside_fixed k T (fun _ _ _ ↦ rfl))
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ht)
  rw [PublicChallenge.average]
  unfold value
  rw [expect_comm (ι := Ks) (κ := Tape),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
  rw [real_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans
    (IntervalDepth.reading_bound k (fresh k) T V (fun _ ↦ ha) _ (hu a))

theorem compare {σ : Type} (first : view → Bool × Bool × σ) (last : σ → CT → Bool)
    (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w (2*b+3)) ε)
    (hs : NativeSize.Limit k d (b+1)) (hb : Builds (TwoStage.source k) (outputs k first last) b)
    (bit : Bool) :
    |score (feed k realView) (pureD (success k first last bit)) -
      score (LiftView.target k) (pureD (success k first last bit))| ≤ loss k + (slack k w ρ + ε) := by
  obtain ⟨V,hv,hu⟩ := SharedReads.footprint k first last hb bit
  obtain ⟨A,ha,he⟩ := NativeSize.block k hs V hv
  exact read k h hl _ (TwoStage.gate k first last hb bit) A V ha he hu

/-! ## Operational IND-CPA with the real key in both branches -/

/-- The real experiment is the operational one, with fresh errors,
the same-key public key and all control ciphertexts. The bound is
on the absolute difference between win probability and one half. -/
theorem indCPA (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w (2*b+3)) ε)
    (hs : NativeSize.Limit k d (b+1)) (A : Attack) (ha : TwoStage.Bounded k A b) :
    bias k (fresh k) A ≤ loss k + (slack k w ρ + ε) := by
  unfold FiniteBlock.bias
  rw [probOutput_congr (rfl : true = true) (operational_eq g N pub (fresh k) A)]
  change |score realView (challenge g N pub A) - 1/2| ≤ _
  rw [PublicChallenge.score_eq,← LiftView.fair k A]
  obtain ⟨J,K,hJ,hK,p,r,first,last,hp,hr,hb⟩ := ha
  let coins : ProbComp (Bool × J × K) := do
    let bit ← $ᵗ Bool
    let i ← p
    let j ← r
    return (bit,i,j)
  let result (z : Bool × J × K) := success k (first z.2.1) (last z.2.2) z.1
  refine SharedReads.coins coins (post k A) (fun z ↦ pureD (result z)) _ _ ?_
    (fun z ↦ compare k _ _ h hl hs (hb z.2.1 z.2.2) z.1)
  intro Y
  simp only [post,coins,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun bit ↦ ?_
  refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hp Y.1) _).trans ?_
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
  refine evalDist_bind_congr' _ fun i ↦ ?_
  refine (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (hr _ _) _).trans ?_
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    result,success]

/-! ## Real versus zero controls with the public key retained -/

/-- Discarding the challenge needs no extra gates. -/
theorem forget {f : view → Bool} (hf : Builds S {f} b) :
    Builds (PublicChallenge.inputs k) {fun X ↦ f X.1} b := by
  have hh : Builds (PublicChallenge.inputs k) (pull Prod.fst S) 0 :=
    .wires fun _ hy ↦ Or.inl hy
  simpa only [pull,Set.image_singleton,zero_add,Function.comp_def] using!
    hh.series (hf.subst Prod.fst)

theorem stored_test (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w b) ε)
    (hd : d ≤ N) (hs : NativeSize.Limit k d b)
    (f : view → Bool) (hf : Builds S {f} b) :
    |score realView (pureD f) - score zeroView (pureD f)| ≤
      loss k + (slack k w ρ + ε) + (slack k w ρ + ε) := by
  let F (X : Input) := f X.1
  have hF : Builds (PublicChallenge.inputs k) {F} b := forget k hf
  obtain ⟨A,V,ha,hv,hu⟩ := NativeSize.read_of_limit k hf hs
  have hr := read k h hl F hF A V ha hv (fun _ ↦ hu)
  have hz := translate k h hl F hF univ (by simpa using hd) 0
    (fun _ ↦ LiftView.plain_zero k) (fun _ _ _ ↦ rfl)
  have he (t : Tape) (X : view) : F (candidates k t X) = f X := rfl
  rw [PublicChallenge.average] at hr
  simp only [he,expect_const univ_nonempty] at hr
  simp only [value,Function.comp_apply,he,expect_const univ_nonempty] at hz
  rw [← zero_law,abs_sub_comm] at hz
  exact (abs_sub_le _ _ _).trans (add_le_add hr hz)

/-- The same premise also bounds the real-versus-zero stored-key
game. Both comparisons use a common ideal distribution. -/
theorem stored (h : Fits k w ρ) (hl : Ordinary d (M+C) w ρ (bill w b) ε)
    (hd : d ≤ N) (hs : NativeSize.Limit k d b) (F : offer) (hf : Mixture S F b) :
    advantage g N pub (fresh k) F ≤ loss k + (slack k w ρ + ε) + (slack k w ρ + ε) := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf',hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf realView zeroView
  exact hu.trans (stored_test k h hl hd hs f hf')

end

end FormalProof4FHE.LWE.GSWOneCircular.LiftGame
