import FormalProof4FHE.LWE.GSWOneCircularWeightedSecret

/-! # Extracting a uniform short vector from the weighted GSW secret -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract
open GSWSelfKey Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Seed (q n d : ℕ) := Matrix (Fin (n + n.choose 2)) (Fin d) (ZMod q)
variable {n q d : ℕ} [NeZero q]

def hash (a : ℕ) (C : Seed q n d) (s : Fin n → Bool) := features a s ᵥ* C

def bump (i : Fin n) (w : Vec q d) : Seed q n d :=
  Matrix.of fun l ↦ if l = finSumFinEquiv (.inl i) then w else 0

omit [NeZero q] in
theorem change_row (a : ℕ) (C : Seed q n d) (s : Fin n → Bool) (i : Fin n)
    (w : Vec q d) :
    hash a (C + bump i w) s = hash a C s + if s i then w else 0 := by
  unfold hash
  rw [vecMul_add]
  congr 1
  funext j
  simp only [vecMul, dotProduct, bump, of_apply, ite_apply, Pi.zero_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases hs : s i <;> simp [features, binaryEmbed, hs]

theorem universal (a : ℕ) :
    LeftoverHash.IsTwoUniversal (Seed q n d) (Fin n → Bool) (Vec q d) (hash a) := by
  intro s t hst
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hst
  let K := {C : Seed q n d // hash a C s = hash a C t}
  let inject (p : K × Vec q d) := p.1.val + bump i p.2
  have hi' : Function.Injective inject := by
    rintro ⟨⟨C,hC⟩,w⟩ ⟨⟨D,hD⟩,z⟩ h
    change C + bump i w = D + bump i z at h
    have hh := congrArg (fun M ↦ hash a M s - hash a M t) h
    simp only [change_row, hC, hD] at hh
    have hw : w = z := by
      cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi hh
      · exact hh
      · exact hh
    subst z
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have hc := Fintype.card_le_of_injective _ hi'
  rw [Fintype.card_prod] at hc
  rw [← Fintype.card_subtype]
  exact hc

noncomputable def loss (q n d : ℕ) := Real.sqrt ((q:ℝ)^d / 2^n) / 2

theorem extract (q n d a : ℕ) [NeZero q] :
    tvDist (LeftoverHash.hashed (hash (q := q) (n := n) (d := d) a))
      ($ᵗ (Seed q n d × Vec q d)) ≤ loss q n d := by
  simpa only [LeftoverHash.ideal, loss, Vec, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] using
    LeftoverHash.leftover_hash_lemma _ (universal (q := q) (n := n) (d := d) a)

def size (k : ℕ) := scale k ^ 3

theorem margin (k : ℕ) :
    modulus k ^ size k * 2^(2*k) ≤ 2 ^ dimension k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : 2*k ≤ scale k ^ 5 := by
    have : scale k ^ 2 ≤ scale k ^ 5 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
    unfold scale at *
    nlinarith
  unfold modulus size
  rw [← pow_mul, ← pow_add, ← pow_add, hn]
  exact Nat.pow_le_pow_right (by decide) (by norm_num; omega)

theorem negligible_loss :
    negligible (fun k ↦ ENNReal.ofReal (loss (modulus k) (dimension k) (size k))) := by
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro k
  apply ENNReal.ofReal_le_ofReal
  unfold loss
  refine (div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow,one_pow,div_pow,one_pow,← pow_mul,Nat.mul_comm k 2]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast margin k

section Compression
variable {m : ℕ}
abbrev Errors (q n m : ℕ) := Matrix (Fin (n + n.choose 2)) (Fin m) (ZMod q)
abbrev Test (q n m : ℕ) := BatchTranscript (ZMod q) (n+n.choose 2) m → ProbComp Bool
variable (χ : ProbComp (ZMod q)) (Z : ProbComp (Errors q n m)) (K : Test q n m)
local notation "HMat" => Matrix (Fin d) (Fin m) (ZMod q)

def finish (C : Seed q n d) (H : HMat) (y : Vec q m) := do
  let E ← Z
  K (C * H + E, y)

def post (P : Seed q n d × Vec q d) := do
  let H ← $ᵗ HMat
  let e ← ProbComp.sampleIID m χ
  finish Z K P.1 H (P.2 ᵥ* H + e)

def compressed (d a : ℕ) :=
  LeftoverHash.hashed (hash (q := q) (n := n) (d := d) a) >>= post χ Z K

def blind (d : ℕ) := do
  let H ← $ᵗ Matrix (Fin d) (Fin m) (ZMod q)
  let C ← $ᵗ Seed q n d
  let y ← $ᵗ Vec q m
  finish Z K C H y

def liftTest (X : BatchTranscript (ZMod q) d m) := do
  let C ← $ᵗ Seed q n d
  let b ← $ᵗ Vec q d
  finish Z K C X.1 ((b ᵥ* X.1) + X.2)

theorem lifted_real :
    evalDist (LearningWithErrors.realExperiment (binary d m χ) (liftTest Z K)) =
    evalDist (($ᵗ (Seed q n d × Vec q d)) >>= post χ Z K) := by
  unfold LearningWithErrors.realExperiment liftTest
  rw [evalDist_bind_bind_swap, separate]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  simp only [binary, embeddedBatchProblem, LearningWithErrors.distr, bind_assoc, pure_bind, post]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Fin d → Bool)) (by simp)]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  conv_rhs =>
    rw [← evalDist_bind_bijective_uniform_cross _
      (AddGroup.addRight_bijective (binaryEmbed (R := ZMod q) s))]
    rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  simp only [add_vecMul, add_assoc]

theorem lifted_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary d m χ) (liftTest Z K)) =
    evalDist (blind Z K d) := by
  simp only [LearningWithErrors.randomExperiment, binary, embeddedBatchProblem,
    LearningWithErrors.uniformDistr, bind_assoc, pure_bind, liftTest, blind]
  refine evalDist_bind_congr' _ fun H ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun C ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q d) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  exact evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective (b ᵥ* H))
    (finish Z K C H)

theorem compression (d a : ℕ) :
    (compressed χ Z K d a).boolDistAdvantage (blind Z K d) ≤
      loss q n d + LearningWithErrors.realAdvantage (binary d m χ) (liftTest Z K) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (lifted_real (d := d) χ Z K),
    probOutput_congr rfl (lifted_uniform (d := d) χ Z K)]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le (post χ Z K) _ _).trans (extract q n d a))

end Compression
end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract
