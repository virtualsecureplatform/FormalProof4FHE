import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbePlain

/-! # Controlling partial agreement at every polynomially bounded iteration -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

open Feedback.Basin (update translated)
open Feedback.Gates (run)

noncomputable def aligned (s : Secret k) (g : Secret k → Secret k) :=
  𝔼 a, if Exceptional k (g a) s then (1:ℝ) else 0

theorem aligned_pos (s : Secret k) (g : Secret k → Secret k) : 0 ≤ aligned k s g := by
  apply Finset.expect_nonneg
  intro a _
  split <;> norm_num

noncomputable def alignment (t : ℕ) (x : X) :=
  aligned k x.1 ((Feedback.Basin.update k plan f x)^[t])

theorem align_law (t : ℕ) :
    expectation src (alignment k f plan t) =
      𝔼 a, tailMass k (run k plan f a t) src := by
  have he (a : Secret k) : (expectation src fun x ↦
      if Exceptional k ((Feedback.Basin.update k plan f x)^[t] a) x.1 then (1:ℝ) else 0) =
      tailMass k (run k plan f a t) src := by
    simp only [tailMass,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
    apply congrArg (expectation _)
    funext s
    rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
    refine congrArg (fun z : ℝ ↦ z / _) ?_
    symm
    refine Fintype.sum_equiv (Equiv.addRight (Feedback.delta k plan s)) _ _ fun a ↦ ?_
    apply congrArg (expectation _)
    funext e
    simp only [run,Equiv.coe_addRight,Feedback.Basin.translated]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [← he]
  simp only [alignment,aligned,expectation,← Finset.mul_expect,Finset.expect_sum_comm]

noncomputable def totalAlignment (t : ℕ) (x : X) :=
  ∑ i : Fin (t+1), alignment k f plan i.val x

theorem upto_le (a : ℕ → ℝ) (hp : ∀ j, 0 ≤ a j) {t i : ℕ} (hi : i ≤ t) :
    a i ≤ ∑ j : Fin (t+1), a j.val :=
  Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin (t+1) ↦ a j.val)
    (fun j _ ↦ hp j.val) (Finset.mem_univ (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (t+1)))

theorem alignment_le {t i : ℕ} (hi : i ≤ t) (x : X) :
    alignment k f plan i x ≤ totalAlignment k f plan t x :=
  upto_le (fun z ↦ alignment k f plan z x)
    (fun z ↦ aligned_pos k x.1 ((Feedback.Basin.update k plan f x)^[z])) hi

variable (F : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (plans : ∀ j, Feedback.Plan j) (P : Polynomial ℕ)

include hl hf in
theorem alignment_secure :
    negligible (fun j ↦ ENNReal.ofReal
      (expectation (source j) (totalAlignment j (F j) (plans j) (P.eval j)))) := by
  let obj := fun j (p : Fin (P.eval j+1) × Secret j) ↦
    tailMass j (run j (plans j) (F j) p.2 p.1.val) (source j)
  choose p _ hp using fun j ↦ Finset.exists_max_image Finset.univ (obj j) Finset.univ_nonempty
  let G := fun j ↦ run j (plans j) (F j) (p j).2 (p j).1.val
  have hg (j i) : Builds (wires j) {fun v ↦ G j v i} ((Feedback.Gates.budget B P).eval j) := by
    rw [Feedback.Gates.eval]
    exact (Feedback.Gates.output j _ _ (hf j) _ _ i).budget
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (p j).1.isLt))
  refine negligible_of_le ?_ (scaled (P+1) (tail_secure G source (plain_flat hl _ G hg)))
  intro j
  apply ENNReal.ofReal_le_ofReal
  unfold totalAlignment
  simp only [sum_expect,align_law,Polynomial.eval_add,Polynomial.eval_one]
  have ht (i : Fin (P.eval j+1)) :
      (𝔼 a, obj j (i,a)) ≤ obj j (p j) :=
    Finset.expect_le Finset.univ_nonempty fun a _ ↦ hp j (i,a) (Finset.mem_univ _)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ht i)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
