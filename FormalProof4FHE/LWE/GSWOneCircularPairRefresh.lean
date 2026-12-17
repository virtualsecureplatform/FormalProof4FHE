import FormalProof4FHE.LWE.GSWOneCircularHalf
import FormalProof4FHE.LWE.GSWOneCircularTangentTwin
import FormalProof4FHE.LWE.GSWOneCircularWeakCompilerThreshold

/-! # Retargeting a fixed-pair approximation to a fresh independent binary secret -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open Product GSWSelfKey GSWBinaryRandomization MultiKeyAffine Prediction

variable {q n r : ℕ} [NeZero q] (m s : Bits n) (u v : Fin n) (a : ℕ)

def change (X : BatchTranscript (ZMod q) n r) :=
  transformTranscript (fun _ ↦ .zero) (fun _ ↦ 0) m X

def back (t : Term q n) : Term q n :=
  let b := (maskEmbed m : Fin n → ZMod q)
  let c := rowSign (R := ZMod q) (.quadratic u v) m
  (fun i ↦ c * (maskSign (m i) * t.1 i +
    (if i = u then 2^a * maskSign (m u) * b v else 0) +
    (if i = v then 2^a * maskSign (m v) * b u else 0)),
    c * (value b t + 2^a * b u * b v))

omit [NeZero q] in
theorem evaluate (t : Term q n) :
    value (binaryEmbed s) (back m u v a t) + 2^a * binaryEmbed s u * binaryEmbed s v =
    rowSign (.quadratic u v) m * (value (binaryEmbed (GSWBinaryRandomization.flip m s)) t +
      2^a * binaryEmbed (GSWBinaryRandomization.flip m s) u * binaryEmbed (GSWBinaryRandomization.flip m s) v) := by
  rw [binaryEmbed_flip]
  have he : dotProduct (signedSecret m (binaryEmbed s)) t.1 =
      ∑ i, binaryEmbed s i * (maskSign (m i) * t.1 i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [signedSecret]; ring
  simp only [value, affineSecret, add_dotProduct, he, back, Pi.add_apply, signedSecret]
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [mul_left_comm (binaryEmbed s _) (rowSign _ m), ← Finset.mul_sum]
  cases hu : m u <;> cases hv : m v <;>
    simp only [rowSign, hu, hv, maskSign, ↓reduceIte, Bool.false_eq_true] <;> ring

def solve (S : Solver q n r) : Solver q n r := fun X ↦
  back m u v a (S (change m X))

omit [NeZero q] in
theorem fail_iff (S : Solver q n r) (T : ℕ) (X : BatchTranscript (ZMod q) n r) :
    fails u v (solve m u v a S) a T (s,X) ↔
      fails u v S a T (GSWBinaryRandomization.flip m s,change m X) := by
  simp only [fails, solve, evaluate]
  rcases rowSign_eq_one_or_negOne (R := ZMod q) (.quadratic u v) m with h|h <;>
    simp only [h, neg_one_mul, one_mul, LatticeCrypto.centeredRepr_natAbs_neg]

variable (χ : ProbComp (ZMod q))

theorem fixed :
    evalDist (change m <$> Tangent.Twin.fixed χ r s) =
      evalDist (Tangent.Twin.fixed χ r (GSWBinaryRandomization.flip m s)) := by
  let P : Shape n r := fun _ ↦ .zero
  let W : Fin r → ZMod q := fun _ ↦ 0
  let E := transformChallenge P W m
  conv_rhs =>
    unfold Tangent.Twin.fixed
    rw [← evalDist_bind_bijective_uniform_cross E (transformChallenge_bijective P W m)]
  simp only [Tangent.Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun f ↦ ?_
  have hs (x : Fin n → ZMod q) : signal P W x = 0 := by funext i; simp [signal, W]
  have hf : transformError P m f = f := by funext j; simp [transformError, P, rowSign]
  have hh := transformTranscript_real P W m (binaryEmbed s) A f
  rw [hs, add_zero, hs, add_zero, hf, ← binaryEmbed_flip] at hh
  exact congrArg (fun X ↦ evalDist (pure X : ProbComp _)) hh

theorem uniform_secret (s : Bits n) :
    evalDist (do
      let b ← $ᵗ Bits n
      let X ← Tangent.Twin.fixed χ r s
      return (GSWBinaryRandomization.flip b s, change b X)) = evalDist (instanceDraw n r χ) := by
  have he := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (flip_uniform_evalDist s)
    (fun x ↦ (fun X ↦ (x,X)) <$> Tangent.Twin.fixed χ r x)
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine evalDist_bind_congr' _ fun b ↦ ?_
    have hh := evalDist_map_eq_of_evalDist_eq (fixed (r := r) b s χ) (fun X ↦ (GSWBinaryRandomization.flip b s,X))
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using hh
  · simp only [instanceDraw, Tangent.Twin.fixed, bind_assoc, pure_bind]

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
