import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyLimits
import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashRow

/-! # Compression of the original stored key at native binary LWE parameters -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)

def flipTest (F : Test k) : Test k := fun s X ↦ !(F s X)

theorem flip_flag (F : Test k) (s : Bits N) (X : Observation k) :
    flag (flipTest k F s X = true) = 1 - flag (F s X = true) := by
  cases h : F s X <;> simp [flag,flipTest,h]

theorem flip_score (F : Test k) :
    score (fresh k) (flipTest k F) = 1 - score (fresh k) F := by
  simp only [score,flip_flag,SquaredBias.expectation_sub,expectation_const]

theorem flip_model (hk : atRoot k ≤ k) (F : Test k) :
    model k hk (flipTest k F) = 1 - model k hk F := by
  simp only [model,benchmark,ideal,PartialSearch.event,Amplify.pure_flag,flip_flag,
    SquaredBias.expectation_sub,expectation_const,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem compare_both (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (F : Test i), Fits i F (J.eval i) →
        |score (fresh i) F - model i hk F| ≤ ε i := by
  obtain ⟨δ,hδ,hd⟩ := compare_model hl (J+1)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd] with i hi
  intro hk F hf
  have ha := hi hk F (fun s ↦ (hf s).budget (by rw [Polynomial.eval_add]; omega))
  have hb := hi hk (flipTest i F) (by
    intro s
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine (hf s) (.constant _ false) (fun a _ ↦ !a))
  rw [flip_score,flip_model] at hb
  exact abs_le.mpr ⟨by linarith only [hb],by linarith only [ha]⟩

def recover (f : Guess k) : Test k := fun s X ↦
  decide (f (storeTranscript (native k)
    (X + (0,StoredParity.signal (native k) (publicSamples k) s))) = s)

noncomputable def recoverCost (B : Polynomial ℕ) := queryPoly (size * (B+1+1))

theorem recover_gates {B : Polynomial ℕ} (f : Guess k)
    (hf : ∀ i, Builds (StoredParity.Circuit.wires k) {fun x ↦ f x i} (B.eval k)) :
    Fits k (recover k f) ((recoverCost B).eval k) := by
  intro s
  let t : Observation k := (0,StoredParity.signal (native k) (publicSamples k) s)
  let X := fun z : Observation k ↦ z + t
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hx : BatchSize (signals k) W X (adder W) := by
    constructor
    · intro i j
      exact (plus hq (input.mask i j) (constant (t.1 i j))).budget (by omega)
    · intro j
      exact (plus hq (input.body j) (constant (t.2 j))).budget (by omega)
  let G := fun z ↦ storeTranscript (native k) (n := N) (p := publicSamples k) (X z)
  have hp : pull G (StoredParity.Circuit.wires k) = pull X (signals k) := by
    unfold StoredParity.Circuit.wires stored pull G signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have h := (Affine.Lossy.Gates.verify k f hf s).subst G
  rw [hp,show pull G {fun x ↦ decide (f x = s)} =
    {fun x ↦ decide (f (G x) = s)} from Set.image_singleton] at h
  rw [recoverCost,query_eval]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,size_eq]
  exact ((bundle hx).series h).budget (Nat.le_succ _)

theorem recovery_score (F : ∀ j, Guess j) :
    score (fresh k) (recover k (F k)) = wins k (F k) := by
  rw [StoredParity.Circuit.Correction.diagonal F k]
  simp only [score,Correction.source,flag,recover,decide_eq_true_eq,Correction.reward,
    Correction.actual]
  apply congrArg (expectation _)
  funext x
  congr 1

noncomputable def compressedRecovery (f : Guess k) :=
  if hk : atRoot k ≤ k then model k hk (recover k f) else 0

/-- Both directions of the comparison use the same native assumption.
The short image replaces only the linear term. All stored-key signals
are added at their original weights. -/
theorem recovery_gap (hl : Hard dimension) (B : Polynomial ℕ) (f : ∀ j, Guess j)
    (hf : ∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal |wins j (f j) - compressedRecovery j (f j)|) := by
  obtain ⟨ε,hε,he⟩ := compare_both hl (recoverCost B)
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [he,smaller] with j hj hk
  rw [compressedRecovery,dite_eq_left hk,← recovery_score j f]
  exact ENNReal.ofReal_le_ofReal (hj hk _ (recover_gates j _ (hf j)))

def CompressedSecurity : Prop :=
  ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
    (∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) →
    negligible (fun j ↦ ENNReal.ofReal (compressedRecovery j (f j)))

theorem circular_iff_compressed (hl : Hard dimension) :
    Circular ↔ CompressedSecurity := by
  rw [circular_iff_oneWay hl]
  constructor
  · intro hw B f hf
    refine negligible_of_le ?_ (negligible_ofReal_add (hw B f hf) (recovery_gap hl B f hf))
    intro j
    apply ENNReal.ofReal_le_ofReal
    linarith only [neg_le_abs (wins j (f j) - compressedRecovery j (f j))]
  intro hw B f hf
  refine negligible_of_le ?_ (negligible_ofReal_add (hw B f hf) (recovery_gap hl B f hf))
  intro j
  apply ENNReal.ofReal_le_ofReal
  linarith only [le_abs_self (wins j (f j) - compressedRecovery j (f j))]

/-! ## Public tests of the ordinary compressed model -/

section

open Mini.Remix.Roll Mini.Remix.Roll.Wet Mini.Remix.Roll.Wet.Public
open Tangent.Clique.Direct.Reorder.Block.Fixed
theorem uniform_eq (F : Observation k → Bool) :
    uniformRate F = 𝔼 X, flag (F X = true) := by
  simp only [uniformRate,Extrapolate.score,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro x _
  cases hx : F x <;> simp [Public.testBit,hx,flag]

theorem ordinary_bound (F : Observation k → Bool) {a : ℕ} (hf : Builds (signals k) {F} a)
    {δ : ℝ} (hb : Public.Bound k (addCost.eval k+(a+1)) δ) :
    score (fresh k) (fun _ ↦ F) ≤ uniformRate F + (δ + fee nativeFlood k) := by
  let g : Trial k k := ⟨fun X ↦ !(F X),fun _ ↦ 0⟩
  have hg : Cheap k g (a+1) :=
    ⟨combine hf (.constant _ false) (fun u _ ↦ !u),zero_fast _ _⟩
  have h : Mini.LayoutFit k k (publicSamples k) := ⟨le_rfl,Nat.sub_le _ _,le_rfl,le_rfl⟩
  have ht := from_uniform h hg hb
  have he : uniformRate g.accept = 1 - uniformRate F := by
    rw [uniform_eq,uniform_eq]
    change (𝔼 X, flag (flipTest k (fun _ ↦ F) (fun _ ↦ false) X = true)) = _
    simp only [flip_flag,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  have hv : acceptance g = 1 - score (fresh k) (fun _ ↦ F) :=
    (selected_score g).symm.trans (flip_score k (fun _ ↦ F))
  linarith only [ht,he,hv]

theorem public_model (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (F : Observation i → Bool),
        Builds (signals i) {F} (J.eval i) →
        model i hk (fun _ ↦ F) ≤ uniformRate F + ε i := by
  let P := addCost+(J+1)
  let B := P+P+1
  choose G hg hm using fun j ↦ Amplify.best_circuit j dimension (B.eval j)
  obtain ⟨δ,hδ,hd⟩ := compare_both hl J
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add (hl B G hg) (small_fee nativeFlood)) hδ,?_⟩
  filter_upwards [hd] with i hi
  intro hk F hf
  have hb : Public.Bound i (addCost.eval i+(J.eval i+1)) (cost dimension i (G i)) := by
    intro t ht
    apply hm
    simpa only [B,P,Polynomial.eval_add,Polynomial.eval_one] using ht
  linarith only [ordinary_bound i F hf hb,(abs_le.mp (hi hk (fun _ ↦ F) (fun _ ↦ hf))).1]

theorem chance_eq (f : Guess k) :
    (𝔼 s, uniformRate (recover k f s)) = (1/2:ℝ)^N := by
  let F := fun s (X : Observation k) ↦ decide (f (storeTranscript (native k) X) = s)
  have ha (s : Bits N) : uniformRate (recover k f s) = uniformRate (F s) := by
    have he : recover k f s = F s ∘ shift (StoredParity.signal (native k) (publicSamples k) s) := by
      funext X
      rcases X with ⟨A,b⟩
      simp only [F,recover,Function.comp_apply,shift,Prod.mk_add_mk,add_zero]
      congr 1
    rw [he,Public.uniform_shift]
  simp_rw [ha,uniform_eq]
  rw [Finset.expect_comm,← Finset.expect_const (ι := Observation k) Finset.univ_nonempty
      ((1/2:ℝ)^N)]
  apply Finset.expect_congr rfl
  intro X _
  have h := Affine.Lossy.Hash.chance k (f (storeTranscript (native k) X))
  simpa only [PartialSearch.event,Amplify.pure_flag,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] using h

end

/-! ## Conditioning on the secret and its short projection -/

abbrev Projection (j : ℕ) := Matrix (Fin (dimension j)) (Fin (dimension (atRoot j)))
  (ZMod (modulus (atRoot j)))
abbrev Image (j : ℕ) := Fin (dimension (atRoot j)) → ZMod (modulus (atRoot j))
abbrev Base (j : ℕ) := Matrix (Fin (dimension (atRoot j)))
  (Fin (count (atRoot j)+count (atRoot j))) (ZMod (modulus (atRoot j)))

noncomputable def cell (hk : atRoot k ≤ k) (F : Observation k → Bool)
    (C : Projection k) (z : Image k) :=
  𝔼 c : Matrix (Fin N) (Fin M) U, 𝔼 h : Recycle.Coins (m) M, 𝔼 H : Base k,
    expectation (matrixErrorSampler N (m) (narrow (atRoot k))) fun E ↦
    expectation (ProbComp.sampleIID M (fresh k)) fun e ↦
      flag (F (expand (modulus k) c h (C * H + E),
        compressed (modulus_split k hk) h H z + e) = true)

theorem cell_range (hk : atRoot k ≤ k) (F : Observation k → Bool)
    (C : Projection k) (z : Image k) : cell k hk F C z ∈ Set.Icc (0:ℝ) 1 := by
  have he {α : Type} [Fintype α] (P : ProbComp α) {f : α → ℝ}
      (ha : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) : expectation P f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(expectation_const P 0).symm.le.trans (Span.mono_E P (fun a ↦ (ha a).1)),
      (Span.mono_E P (fun a ↦ (ha a).2)).trans_eq (expectation_const P 1)⟩
  have hu {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
      (ha : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) : (𝔼 a, f a) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Finset.le_expect Finset.univ_nonempty fun a _ ↦ (ha a).1,
      Finset.expect_le Finset.univ_nonempty fun a _ ↦ (ha a).2⟩
  unfold cell
  refine hu fun c ↦ hu fun h ↦ hu fun H ↦ he _ fun E ↦ he _ fun e ↦ ?_
  unfold flag
  split <;> simp

theorem front {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) = 𝔼 b, 𝔼 c, 𝔼 a, f a b c := by
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl (fun _ _ ↦ Finset.expect_comm _ _ _)

theorem model_eq (hk : atRoot k ≤ k) (F : Test k) :
    model k hk F = 𝔼 C : Projection k, 𝔼 s, cell k hk (F s) C (binaryEmbed s ᵥ* C) := by
  simp only [model,benchmark,ideal,PartialSearch.event,Amplify.pure_flag,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  unfold cell
  conv_rhs =>
    rw [← front]
    arg 2
    ext c
    rw [← front]
    arg 2
    ext h
    rw [← front]
  apply Finset.expect_congr rfl
  intro c _
  apply Finset.expect_congr rfl
  intro h _
  apply Finset.expect_congr rfl
  intro H _
  apply Finset.expect_congr rfl
  intro C _
  rw [HelperEntropy.exchange]

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
