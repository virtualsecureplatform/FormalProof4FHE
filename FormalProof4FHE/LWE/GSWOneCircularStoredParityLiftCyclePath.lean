import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleVariance

/-! # The law of a random sequence of unit cycles -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Path
variable {X B : Type} [AddCommGroup X] [Fintype X] [Fintype B] [SampleableType B]
    (T : B → X)

noncomputable def path : ℕ → ProbComp X
  | 0 => pure 0
  | t+1 => do
    let b ← $ᵗ B
    let y ← path t
    pure (T b + y)

theorem heat_law (F : X → ℝ) (t : ℕ) (x : X) :
    heat T F t x = expectation (path T t) (fun y ↦ F (x+y)) := by
  induction t generalizing x with
  | zero => simp [heat,path,expectation_pure]
  | succ t ih =>
    simp only [heat,path,Span.bind_E,expectation_pure,ih,add_assoc]
    rw [SquaredBias.expectation_uniform_eq_sum_div,Fintype.expect_eq_sum_div_card]

theorem heat_bound (F : X → ℝ) {ε : ℝ} (hf : ∀ x, |F x| ≤ ε) (t : ℕ) (x : X) :
    |heat T F t x| ≤ ε := by
  rw [heat_law]
  exact bounded _ _ fun _ ↦ hf _

omit [Fintype X] [SampleableType B] in
theorem heat_project (P : X →+ X) (hp : ∀ b, P (T b) = T b)
    (F : X → ℝ) (t : ℕ) (x : X) :
    heat T (fun v ↦ F (P v)) t x = heat T F t (P x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [heat,ih,map_add,hp]

end Path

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

theorem direction_zero : ∃ p, direction k p = 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨(i,i),by simp [direction,Distinct]⟩

theorem direction_project (p : I × I) : project k (direction k p) = direction k p := by
  by_cases hk : 7 ≤ k
  · rw [direction,dite_eq_left hk]
    split
    next h =>
      rw [project,dite_eq_left hk]
      exact fixed _ _ _ (square_neutral _ _ _ _ h)
    exact map_zero _
  simp [direction,hk]

noncomputable def afterSteps (D : ViewObserver k) (t : ℕ) :=
  expectation (path (direction k) t) fun z ↦ Sketch.accept (K >>= alter k z D)

theorem after_eq (D : ViewObserver k) (t : ℕ) :
    afterSteps k D t - Sketch.accept (U >>= D) = heat (direction k) (test k D) t 0 := by
  rw [heat_law]
  simp only [zero_add,test_eq,SquaredBias.expectation_sub,expectation_const,afterSteps]

theorem after_zero (D : ViewObserver k) : afterSteps k D 0 = Sketch.accept (K >>= D) := by
  have hh := after_eq k D 0
  rw [heat,test_zero,key_law] at hh
  exact sub_left_injective hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
