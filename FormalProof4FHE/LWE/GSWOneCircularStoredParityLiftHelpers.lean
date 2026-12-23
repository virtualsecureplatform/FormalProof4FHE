import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftNative

/-! # Selecting a recovery helper with the entire genuine key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)
local notation "E" => allBits k
local notation "hg" => Orbit.levels k

variable {m : ℕ} (A : Fin m → Guess k)

noncomputable def totalMass (v : View k) :=
  ∑ i, fraction k E hg (A i) v

noncomputable def missed (f : Guess k) (r : ℕ) :=
  expectation K fun v ↦
    if accepts k (raw k v) (f v) ∧ (r:ℝ) * totalMass k A v < 1 then (1:ℝ) else 0

theorem totalMass_eq :
    expectation K (totalMass k A) = ∑ i, success k E hg (propose k (A i)) := by
  simp only [score_eq,totalMass,expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem compare (f : Guess k) (r : ℕ) :
    missed k A f r ≤ Rows.score k f ∧
    Rows.score k f ≤ missed k A f r + r * expectation K (totalMass k A) := by
  rw [missed,Rows.score,← expectation_const_mul,← expectation_add]
  constructor
  · apply Span.mono_E
    intro v
    unfold raw
    split_ifs <;> grind
  apply Span.mono_E
  intro v
  have hn : 0 ≤ (r:ℝ) * totalMass k A v := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ fraction_nonneg k E hg (A i) v)
  unfold raw
  split_ifs <;> grind

theorem selected (v : View k) (i : Fin m) :
    fraction k E hg (A i) v ≤ totalMass k A v :=
  Finset.single_le_sum (fun j _ ↦ fraction_nonneg k E hg (A j) v) (Finset.mem_univ i)

variable (hl : Hard dimension) (L P : Polynomial ℕ)
    (G : ∀ j, Fin (L.eval j + 1) → Guess j)
    (hG : ∀ j i a, Builds (wires j) {fun v ↦ G j i v a} (P.eval j))

include hl hG in
theorem helpers (R : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (((R.eval j : ℕ) : ℝ) *
      expectation (real (native j) (dimension j) (publicSamples j) (fresh j)) (totalMass j (G j)))) := by
  let sc := fun j i ↦ success j (allBits j) (Orbit.levels j) (propose j (G j i))
  choose a _ ha using fun j ↦ Finset.exists_max_image Finset.univ (sc j) Finset.univ_nonempty
  have hu := scaled (fun j ↦ G j (a j)) hl P (fun j ↦ hG j _) (R * (L+1))
  refine negligible_of_le ?_ hu
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [totalMass_eq]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (ha j)) (Nat.cast_nonneg _)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Nat.cast_mul,mul_assoc]

def Uncovered : Prop :=
  ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
    (∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j)) →
    ∃ (L P R : Polynomial ℕ) (G : ∀ j, Fin (L.eval j + 1) → Guess j),
      (∀ j i a, Builds (wires j) {fun v ↦ G j i v a} (P.eval j)) ∧
      negligible (fun j ↦ ENNReal.ofReal (missed j (G j) (F j) (R.eval j)))

include hl in
theorem circular_iff_helpers : Circular ↔ Uncovered := by
  rw [Rows.circular_iff_prefix hl]
  constructor
  · intro hs B F h
    refine ⟨0,B,1,fun j _ ↦ F j,fun j _ ↦ h j,negligible_of_le ?_ (hs B F h)⟩
    intro j
    exact ENNReal.ofReal_le_ofReal (compare j _ _ _).1
  intro hs B F h
  obtain ⟨L',P',R',G',hG',he⟩ := hs B F h
  refine negligible_of_le ?_ (negligible_ofReal_add he (helpers hl L' P' G' hG' R'))
  intro j
  exact ENNReal.ofReal_le_ofReal (compare j _ _ _).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full
