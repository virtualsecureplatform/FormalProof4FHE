import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelective

/-! # Full access to selected columns before choosing the remaining measurements -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)


open scoped Classical
variable {T : Type} (read : Batch k → T) {r : ℕ} (W : T → Plan k r)

def partialRead : Prop :=
  ∀ t (Y : AType), invisible k (W t) Y → (∀ j, I j = true → ∀ i, Y i j = 0) →
    ∀ A y, read (A + Y,y) = t ↔ read (A,y) = t

def fill (A : AType) (b : Body k) (X : Batch k) : Batch k :=
  (mix k I A X.1,joinBody k I b X.2)

theorem filled (hp : partialRead k I read W) (A : AType) (b : Body k) :
    measured k (read ∘ fill k I A b) W := by
  intro t Y hy B y
  have hi : invisible k (W t) (mix k I 0 Y) := by
    intro j l
    cases h : I j
    · simpa [mix,h] using hy j l
    simp [mix,h,dotProduct]
  have hz : ∀ j, I j = true → ∀ i, mix k I 0 Y i j = 0 := by
    intro j hj i
    simp [mix,hj]
  have he : mix k I A (B+Y) = mix k I A B + mix k I 0 Y := by
    ext i j
    cases h : I j <;> simp [mix,h]
  simp only [Function.comp_apply,fill,he]
  exact hp t _ hi hz _ _

def tape (a : Secret k → Body k) (s : Secret k) : ProbComp (Batch k) :=
  (fun B : AType ↦ (B,binaryEmbed s ᵥ* B + a s)) <$> ($ᵗ AType)

noncomputable def limit (r : ℕ) := (((M * 2^r : ℕ) : ℝ) + 1) / 2^N

theorem tape_bound [Fintype T] (hp : partialRead k I read W)
    (A : AType) (b : Body k) (a : Secret k → Body k) (g : T → Secret k) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType)
      fun B ↦ if g (read (fill k I A b (B,binaryEmbed s ᵥ* B + a s))) = s
        then (1:ℝ) else 0) ≤ limit k r := by
  let R₀ := read ∘ fill k I A b
  have hh := law_hit_bound k R₀ (fun t ↦ {g t}) (tape k a) (by
    intro s t h
    rw [tape,expectation_map,leaf k R₀ s t h,flat_uniform])
    _ 1 (measured_card k R₀ W (filled k I read W hp A b)) (by simp)
  simpa only [R₀,Function.comp_apply,tape,expectation_map,Finset.mem_singleton,
    Nat.cast_one,limit,eq_comm] using hh


theorem tagged_masks [Fintype T] (hp : partialRead k I read W)
    (a b : Secret k → Body k) (g : T → Secret k)
    {U : Type} [Fintype U] (A : U → AType) (tag : Secret k → U) (out : U → Body k)
    (h : ∀ s j, I j = true → b s j = out (tag s) j) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType)
      fun B ↦ if g (read (fill k I (A (tag s)) (b s) (B,binaryEmbed s ᵥ* B + a s))) = s
        then (1:ℝ) else 0) ≤ Fintype.card U * limit k r := by
  let p := fun u s (B : AType) ↦
    if g (read (fill k I (A u) (out u) (B,binaryEmbed s ᵥ* B + a s))) = s then (1:ℝ) else 0
  have he (s : Secret k) (B : AType) :
      fill k I (A (tag s)) (b s) (B,binaryEmbed s ᵥ* B + a s) =
      fill k I (A (tag s)) (out (tag s)) (B,binaryEmbed s ᵥ* B + a s) := by
    refine Prod.ext rfl ?_
    funext j
    cases hj : I j <;> simp [fill,joinBody,hj,h s j]
  simp_rw [he]
  let v := fun u s ↦ expectation ($ᵗ AType) (p u s)
  have hm (s : Secret k) : v (tag s) s ≤ ∑ u, v u s := by
    refine Finset.single_le_sum (f := fun u ↦ v u s) ?_ (Finset.mem_univ (tag s))
    intro u _
    unfold v
    conv_lhs => rw [← expectation_const ($ᵗ AType) (0:ℝ)]
    apply Span.mono_E
    intro B
    unfold p
    split <;> norm_num
  refine (Span.mono_E ($ᵗ Secret k) hm).trans ?_
  have hv : expectation ($ᵗ Secret k) (fun s ↦ ∑ u, v u s) =
      ∑ u, expectation ($ᵗ Secret k) (v u) := by
    unfold expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hv]
  exact (Finset.sum_le_sum (fun u _ ↦ tape_bound k I read W hp (A u) (out u) a g)).trans
    (by simp)

theorem tag_bound [Fintype T] (hp : partialRead k I read W)
    (A : AType) (a b : Secret k → Body k) (g : T → Secret k)
    {U : Type} [Fintype U] (tag : Secret k → U) (out : U → Body k)
    (h : ∀ s j, I j = true → b s j = out (tag s) j) :
    (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ AType)
      fun B ↦ if g (read (fill k I A (b s) (B,binaryEmbed s ᵥ* B + a s))) = s
        then (1:ℝ) else 0) ≤ Fintype.card U * limit k r :=
  tagged_masks k I read W hp a b g (fun _ ↦ A) tag out h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
