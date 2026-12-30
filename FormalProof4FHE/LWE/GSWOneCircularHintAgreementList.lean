import FormalProof4FHE.LWE.GSWOneCircularHintAgreementAll

/-! # Membership of the true binary hint in a fixed list -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintAgreement
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open SampleMix (fixed)
open SignedError (symmetric)
open PairSyndrome (hint)

open HintHole (test)
open EdgeReflection (reflect)

/-! ## A single test of all hint coordinates -/

section

/-! ## Joint acceptance on the genuine table and all nontrivial fixed reflections -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

noncomputable def agree (r : ℕ) (F : offer) : Test :=
  every n (fun c ↦ HintVote.votes k c r F)

noncomputable def budget (r : ℕ) (P : Polynomial ℕ) :=
  size^2 * (HintVote.budget r P + 1)

theorem efficient (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (agree k r F) ((budget r P).eval k) := by
  apply TableMoment.grow (size_bound (fun c ↦ HintVote.efficient k c r P _ hf))
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,size_eq]
  exact Nat.mul_le_mul_right _ (SumVotes.columns k)

theorem good {r : ℕ} {F : offer} {δ : ℝ} (h : HintPattern.Bound k r F δ) :
    1 - score quad (agree k r F) ≤ (n:ℝ) * (1 - TriangleWeak.outcome k r F + δ) :=
  lower quad _ (fun i ↦ (h i).1)

theorem bad {r : ℕ} {F : offer} {δ : ℝ} (h : HintPattern.Bound k r F δ)
    (p : Rows) (hp : ∃ c, p c = true) :
    score quad (agree k r F ∘ reflect k p) ≤ 2 * (1 - TriangleWeak.outcome k r F + δ) := by
  obtain ⟨c,hc⟩ := hp
  rw [agree,pre]
  exact (upper quad _ c).trans ((h c).2 p hc)

theorem decoded (h x : Rows) (D : Test) :
    SingleHint.aligned k (fun _ ↦ D ∘ SingleHint.decode k x) h =
      D ∘ reflect k (Parity.combine x h) := by
  funext X
  obtain ⟨Y,rfl⟩ := (SingleHint.decode k h).surjective X
  have he : Parity.combine (Parity.combine x h) h = x := by
    funext j
    simp [Parity.combine]
  simp only [SingleHint.aligned,Function.comp_apply,Equiv.symm_apply_apply,
    HintHole.compose,he]

theorem reject {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (h x : Rows) (hx : x ≠ h) :
    score quad (SingleHint.aligned k (fun _ ↦ agree k r F ∘ SingleHint.decode k x) h) ≤
      2 * (1 - TriangleWeak.outcome k r F + δ) := by
  rw [decoded]
  apply bad k hb
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hx
  exact ⟨c,by cases hs : h c <;> cases ht : x c <;> simp_all [Parity.combine]⟩

end

end

/-! ## Testing membership of the true hint in a specified list -/

section

/-! ## Lists at fixed values of the complete hint -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

variable {l : ℕ}

noncomputable def conditional (h : Rows) (D : Test) :=
  score quad (D ∘ (SingleHint.decode k h).symm)

noncomputable def judge (r : ℕ) (F : offer) (A : Fin l → Rows) :=
  anyYes (fun i ↦ SingleHint.read k (agree k r F) (A i))

noncomputable def price (r : ℕ) (P Q : Polynomial ℕ) :=
  Q * (FirstMask.budget (budget r P)+1+1)+1

theorem polynomial (r : ℕ) (P Q : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) (A : Fin l → Rows) (hl : l ≤ Q.eval k) :
    Mixture T (judge k r F A) ((price r P Q).eval k) := by
  apply TableMoment.grow (either_size
    (fun i ↦ SingleHint.build k _ (efficient k r P _ hf) (A i)))
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _

theorem contains {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (h : Rows) (A : Fin l → Rows) (ha : h ∈ Set.range A) :
    1 - conditional k h (judge k r F A) ≤ (n:ℝ)*(1 - TriangleWeak.outcome k r F + δ) := by
  obtain ⟨i,rfl⟩ := ha
  rw [conditional,judge,either_pre]
  refine le_trans ?_ (good k hb)
  apply sub_le_sub_left
  refine le_trans ?_ (either_lower _ _ i)
  simp [SingleHint.read,Function.comp_def]

theorem misses {r : ℕ} {F : offer} {δ : ℝ} (hb : HintPattern.Bound k r F δ)
    (h : Rows) (A : Fin l → Rows) (ha : h ∉ Set.range A) :
    conditional k h (judge k r F A) ≤ (l:ℝ)*(2*(1 - TriangleWeak.outcome k r F + δ)) := by
  rw [conditional,judge,either_pre]
  exact either_upper quad _ fun i ↦ reject k hb h (A i) (fun he ↦ ha ⟨i,he⟩)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.HintAgreement
