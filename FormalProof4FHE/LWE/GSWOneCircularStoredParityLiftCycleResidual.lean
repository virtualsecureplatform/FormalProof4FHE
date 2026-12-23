import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleFactors

/-! # The residual consists of isolated successes with no small witness -/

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

variable (f : Guess k)
local notation "src" => Correction.source k

local notation "μ" => path (direction k) (duration.eval k)
local notation "Δ" => Edges k
variable (hl : Hard dimension) (B : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (wires j) {fun v ↦ F j v i} (B.eval j))

variable (m : ℕ)
local notation "A" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (b : ℕ)

noncomputable def residualMass := expectation K fun x ↦ expectation ν fun z ↦
  if Isolated k f m x z ∧ ¬Witness k f x b then (1:ℝ) else 0

theorem residual_bounds (hm : 0 < m) :
    residualMass k f m b ≤ Rows.score k f ∧
    Rows.score k f ≤ residualMass k f m b +
      (((factor b + m*m:ℕ):ℝ)*pairedCredit k f) := by
  have he : residualMass k f m b ≤ isolatedMass k f m ∧
      isolatedMass k f m ≤ residualMass k f m b + covered k f b := by
    constructor
    · apply Span.mono_E
      intro v
      apply Span.mono_E
      intro z
      split_ifs <;> grind
    unfold residualMass covered
    rw [← expectation_add]
    apply Span.mono_E
    intro v
    rw [← expectation_const ν (if Good k f v 0 ∧ Witness k f v b then (1:ℝ) else 0),
      ← expectation_add]
    apply Span.mono_E
    intro z
    have hg : Isolated k f m v z → Good k f v 0 := by
      intro h
      simpa using (h ⟨0,hm⟩ ⟨0,hm⟩).mpr rfl
    split_ifs <;> grind
  rw [← genuine_score]
  have hh := isolated_bounds k f m hm
  refine ⟨he.1.trans hh.1,?_⟩
  rw [Nat.cast_add,add_mul,← add_assoc]
  exact hh.2.trans (add_le_add (he.2.trans (add_le_add le_rfl (covered_bound _ _ _))) le_rfl)

noncomputable def expensePoly (P : Polynomial ℕ) :=
  (Polynomial.C 2 * (P+1)^2)^2 * (P+1)

theorem expense_eval (P : Polynomial ℕ) :
    (expensePoly P).eval k = factor (P.eval k) := by
  simp [expensePoly,factor]

include hl hf in
theorem covered_secure (P : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (covered j (F j) (P.eval j))) := by
  refine negligible_of_le ?_ (scaled (expensePoly P) (paired_decay hl B F hf))
  intro j
  rw [expense_eval]
  exact ENNReal.ofReal_le_ofReal (covered_bound j _ _)

include hl hf in
theorem residual_iff (P Q' : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (Rows.score j (F j))) ↔
    negligible (fun j ↦ ENNReal.ofReal
      (residualMass j (F j) (Q'.eval j + 1) (P.eval j))) := by
  constructor
  · intro hs
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal
      (residual_bounds j (F j) _ _ (Nat.succ_pos _)).1) hs
  intro hs
  refine negligible_of_le ?_ (negligible_ofReal_add hs
    (scaled (expensePoly P + (Q'+1)*(Q'+1)) (paired_decay hl B F hf)))
  intro j
  simp only [Polynomial.eval_add,expense_eval,Polynomial.eval_mul,Polynomial.eval_one]
  exact ENNReal.ofReal_le_ofReal (residual_bounds j (F j) _ _ (Nat.succ_pos _)).2

include hl in
theorem circular_iff_residual :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ j, Guess j),
      (∀ j i, Builds (wires j) {fun v ↦ G j v i} (P.eval j)) →
      ∃ R' Q' : Polynomial ℕ, negligible (fun j ↦ ENNReal.ofReal
        (residualMass j (G j) (Q'.eval j + 1) (R'.eval j))) := by
  rw [Rows.circular_iff_prefix hl]
  constructor
  · intro hs P G hg
    exact ⟨1,1,(residual_iff hl P G hg 1 1).mp (hs P G hg)⟩
  intro hs P G hg
  obtain ⟨R',Q',hr⟩ := hs P G hg
  exact (residual_iff hl P G hg R' Q').mpr hr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
