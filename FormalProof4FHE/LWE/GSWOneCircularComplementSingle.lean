import FormalProof4FHE.LWE.GSWOneCircularComplementWeights

/-! # A hidden uniform single-control flip on an actual fresh key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
open Interaction Extrapolate

open Prediction GSWSelfKey GSWSampling GSWStoredSecurityView GSWMixedStoredView Flip
variable {q n d : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)

omit [NeZero q] in
theorem compose_sign (S : Groups n) (i : Fin n) (c : Fin M) (z : ZMod q) :
    reflect (flag g p S c) (reflect (flag g p {i} c) z) =
      reflect (flag g p (toggle i S) c) z := by
  refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun a ↦ ?_) (fun k ↦ ?_) c
  · simp [flag, reflect]
  by_cases hi : (selfKeyPosition n g.levels k).1 = i
  · by_cases h : i ∈ S <;> simp [flag, reflect, member, hi, h]
  · by_cases h : (selfKeyPosition n g.levels k).1 ∈ S <;>
      simp [flag, reflect, member, hi, h]

theorem compose (S : Groups n) (i : Fin n) (X : Raw) :
    flipRaw g p S (flipRaw g p {i} X) = flipRaw g p (toggle i S) X := by
  have he : guessAt (indicator {i}) S = indicator (toggle i S) := by
    funext u
    by_cases hi : u = i
    · subst u
      by_cases h : i ∈ S <;> simp [guessAt, indicator, member, Parity.flipBy, Parity.combine, h]
    simp [guessAt, indicator, member, Parity.flipBy, Parity.combine, hi]
  have hn : negateRows g p S (negateRows g p {i} X) = negateRows g p (toggle i S) X := by
    apply Prod.ext
    · ext a c
      exact compose_sign g p S i c (X.1 a c)
    · funext c
      exact compose_sign g p S i c (X.2 c)
  change flipRaw g p S (negateRows g p {i} X + stamp g p (indicator {i})) = _
  rw [Complement.transform, hn, he]
  rfl

theorem compose_map (S : Groups n) (i : Fin n) (X : StoredView g n p) :
    publicMap g p S (publicMap g p {i} X) = publicMap g p (toggle i S) X := by
  simp only [publicMap, readView_storeTranscript, compose]

theorem empty (X : Raw) : flipRaw g p ∅ X = X := by
  have he (c : Fin M) : flag g p (∅ : Groups n) c = none := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c <;>
      simp [flag]
  have hz (c : Fin M) : jointMessages g (indicator (∅ : Groups n)) c = 0 := by
    refine Fin.addCases (m := p) (n := n * ((n+1)*g.levels)) (fun i ↦ ?_) (fun k ↦ ?_) c <;>
      simp [jointMessages, selfKeyMessages, indicator, binaryEmbed]
  apply Prod.ext
  · ext i c
    change reflect (flag g p ∅ c) (X.1 i c) + (stamp g p (indicator (∅ : Groups n))).1 i c = _
    simp [he, stamp, maskShift, hz, reflect]
  · funext c
    simp [flipRaw, negateRows, he, stamp, bodyShift, hz, reflect]

noncomputable def value (S : Groups n) := score (real g n p χ) (applyTo g p D S)

theorem origin : value χ g p D ∅ = score (real g n p χ) D := by
  rw [value, real_score, real_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (score (Twin.fixed χ M s))
  funext X
  simp only [mark, liftObserver, applyTo, publicMap, readView_storeTranscript, empty]

variable [NeZero n]

def one : ProbComp (StoredView g n p) := do
  let X ← real g n p χ
  let i ← $ᵗ Fin n
  return publicMap g p {i} X

theorem single_gap (S : Groups n) :
    delta (real g n p χ) (one (n := n) χ g p) (applyTo g p D S) = gradient (value χ g p D) S := by
  rw [delta, gradient, value]
  apply congrArg (score (real g n p χ) (applyTo g p D S) - ·)
  unfold score one
  simp only [bind_assoc, pure_bind, applyTo, compose_map, value]
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  rfl

def observer (d : ℕ) := compile (applyTo g p D) (d/2)

noncomputable def bias (d : ℕ) :=
  delta (real g n p χ) (one (n := n) χ g p) (observer g p D d)

theorem reduction (h : d ≤ n) :
    2 * (n:ℝ)^2 * bias χ g p D d = difference χ g p D h := by
  rw [bias, observer, compile_eq _ _ _ _ (single_gap χ g p D) _ (by omega),
    Single.origin, difference]
  apply congrArg (score (real g n p χ) D - ·)
  have ht := sample_score χ g p D h
  rw [← Flip.Original.PrefixGame.Shared.Random.layer_expect]
  simp only [publicGap, Finset.expect_sub_distrib,
    Finset.expect_const (Flip.Original.PrefixGame.Shared.Random.inhabited
      (show d/2 ≤ n by omega))] at ht
  exact sub_left_inj.mp ht.symm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement.Single
