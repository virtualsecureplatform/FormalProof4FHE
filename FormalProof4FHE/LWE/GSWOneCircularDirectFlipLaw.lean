import FormalProof4FHE.LWE.GSWOneCircularDirectFlip

/-! # Distribution of the transformed fresh transcript -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
open GSWSampling GSWSelfKey Prediction Restriction Interaction Extrapolate

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (S : Groups n) (v : Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "E" => edge g p S v

def masks (b : Bool) (A : Masks q n M) : Masks q n M :=
  fun i c ↦ reflect (E c) (A i c) + tweak v b (E c) i

def perm (b : Bool) : Equiv.Perm (Masks q n M) where
  toFun := masks g p S v b
  invFun := masks g p S v b
  left_inv A := by
    ext i c
    simp only [masks]
    cases h : E c <;> simp [reflect, tweak]; abel
  right_inv A := by
    ext i c
    simp only [masks]
    cases h : E c <;> simp [reflect, tweak]; abel

def applyGuess (b : Bool) (X : Raw) : Raw :=
  (masks g p S v b X.1, fun c ↦ reflect (E c) (X.2 c) + constant b (E c))

def rows (s : Bits n) (A : Masks q n M) (f : Fin M → ZMod q) : Raw :=
  (A, vecMul (binaryEmbed s) A + f + signal g p s S)

theorem transform (hv : v ∉ S) (s : Bits n) (b : Bool) (A : Masks q n M)
    (f : Fin M → ZMod q) :
    applyGuess g p S v b (rows g p S s A f) =
      rows g p (enlarge S v s b) s (masks g p S v b A) (fun c ↦ reflect (E c) (f c)) := by
  refine Prod.ext rfl ?_
  funext c
  simp only [applyGuess, rows, Pi.add_apply]
  rw [← phase g p S v hv s b c]
  simp only [vecMul, masks, dotProduct, mul_add, Finset.sum_add_distrib]
  unfold reflect
  split
  · simp only [mul_neg, Finset.sum_neg_distrib]
    abel
  · abel

theorem symmetry (R : ℕ) (a : Option (Fin n × ZMod q)) :
    evalDist (reflect a <$> UniformInterval.draw q R) =
      evalDist (UniformInterval.draw q R) := by
  cases a
  · simp [reflect, map_eq_bind_pure_comp, Function.comp_def]
  simp only [UniformInterval.draw, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  let J : Equiv.Perm (Fin (2*R+1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross J J.bijective]
  refine evalDist_bind_congr' _ fun i ↦ ?_
  have hi : (J i).val + i.val = 2*R := by simp [J, Fin.rev]; omega
  have he := congrArg (fun t : ℕ ↦ (t : ZMod q)) hi
  push_cast at he
  have h : reflect (some ‹Fin n × ZMod q›) (UniformInterval.value q R i) =
      UniformInterval.value q R (J i) := by
    simp [reflect, UniformInterval.value]
    linear_combination -he
  rw [h]

variable (R : ℕ) (D : Observer g n p)
local notation "U" => UniformInterval.draw q R

def branch (b : Bool) (X : Raw) := liftObserver g n p D (applyGuess g p S v b X)

def experiment (s : Bits n) : ProbComp Raw := do
  let A ← $ᵗ Masks q n M
  let f ← ProbComp.sampleIID M U
  return rows g p S s A f

theorem law (hv : v ∉ S) (s : Bits n) (b : Bool) :
    evalDist (experiment g p S R s >>= branch g p S v D b) =
      evalDist (Twin.fixed U M s >>= observe g p D s (enlarge S v s b)) := by
  simp only [experiment, branch, Twin.fixed, observe, bind_assoc, pure_bind]
  let P := perm g p S v b
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross P P.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have he : evalDist ((fun f c ↦ reflect (E c) (f c)) <$> ProbComp.sampleIID M U) =
      evalDist (ProbComp.sampleIID M U) := by
    rw [ProbComp.sampleIID, FiniteProduct.map_fin_mOfFn _ _ (fun c ↦ reflect (E c))]
    exact FiniteProduct.evalDist_fin_mOfFn_congr _ _ _ fun c ↦ symmetry R _
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq he
    (fun f ↦ liftObserver g n p D (rows g p (enlarge S v s b) s (P A) f))
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at hr
  simp_rw [transform g p S v hv]
  exact hr

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
