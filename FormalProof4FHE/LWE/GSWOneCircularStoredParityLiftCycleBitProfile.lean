import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleBitPerKey

/-! # Simultaneous isolation and distance conditions for a fixed accepted view -/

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


variable (g : Guess k)

def Profile (v : View k) (z : Arr) : Prop :=
  Isolated k f m v z ∧ ¬NearPair k m f f v z ∧ ¬NearPair k m f g v z ∧
  m * N ≤ 2 * (overlapMatrix k m f v z).rank * (N + m * (k+1))

noncomputable def exceptionRate (v : View k) :=
  expectation ν fun z ↦
    if Good k f v 0 ∧ ¬Profile k m f g v z then (1:ℝ) else 0

theorem rate_pos (v : View k) : 0 ≤ exceptionRate k m f g v := by
  unfold exceptionRate expectation
  refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  dsimp only
  split <;> norm_num

theorem exception_bound (hm : 0 < m) :
    expectation K (exceptionRate k m f g) ≤ ((m*m:ℕ):ℝ)*pairedCredit k f +
      (nearMass k m f f + nearMass k m f g) := by
  apply le_trans _ (add_le_add (total_cost k f m) le_rfl)
  unfold nearMass
  rw [← expectation_add,← expectation_add]
  apply Span.mono_E
  intro v
  rw [exceptionRate,← expectation_add,← expectation_add]
  apply Span.mono_E
  intro z
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun ij _ ↦ nonnegative k f m v z ij)
  split
  next h =>
    by_cases hi : Isolated k f m v z
    · have hx : NearPair k m f f v z ∨ NearPair k m f g v z := by
        by_contra! he
        exact h.2 ⟨hi,he.1,he.2,per_key_rank k m f v z h.1 he.1⟩
      rcases hx with hh|hh <;> rw [ite_eq_left hh] <;> split <;> linarith
    have hu := (isolated_point k f m hm v z).2
    rw [credit,ite_eq_left h.1,ite_eq_right hi] at hu
    split_ifs <;> linarith
  split_ifs <;> linarith

variable (F G : ∀ j, Guess j) (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))
    (C : Polynomial ℕ) (hg : ∀ j i, Builds (wires j) {fun v ↦ G j v i} (C.eval j))
    (P : Polynomial ℕ)

include hl hf hg in
theorem exception_secure :
    negligible (fun j ↦ ENNReal.ofReal (expectation (real (native j) (dimension j)
      (publicSamples j) (fresh j)) (exceptionRate j (P.eval j+1) (F j) (G j)))) := by
  refine negligible_of_le ?_ (negligible_ofReal_add
    (scaled ((P+1)*(P+1)) (paired_decay hl B F hf))
    (negligible_ofReal_add (near_secure hl B F F hf (P+1)) (near_secure hl C F G hg (P+1))))
  intro j
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul]
  exact ENNReal.ofReal_le_ofReal (exception_bound j _ _ _ (Nat.succ_pos _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
