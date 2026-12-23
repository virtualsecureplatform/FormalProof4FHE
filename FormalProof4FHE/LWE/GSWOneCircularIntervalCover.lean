import FormalProof4FHE.LWE.GSWOneCircularWeakCompilerThreshold

/-! # Embedding every target noise ticket in a wider translated interval -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment


variable {q m : ℕ} [NeZero q] (R B : ℕ)
local notation "Tickets" r => (Fin m → Fin (2 * r + 1))
local notation "Vec" => (Fin m → ZMod q)

def errors (x : Tickets R) : Vec := fun i ↦ UniformInterval.value q R (x i)

theorem law :
    evalDist (errors (q := q) (m := m) R <$> ($ᵗ (Tickets R))) =
      evalDist (ProbComp.sampleIID m (UniformInterval.draw q R)) := by
  have h := evalDist_map_eq_of_evalDist_eq
    (FiniteProduct.evalDist_sampleIID_uniform (alpha := Fin (2 * R + 1)) m) (errors (q := q) R)
  rw [← h]
  unfold errors ProbComp.sampleIID UniformInterval.draw
  rw [FiniteProduct.map_fin_mOfFn_const]

variable (d : Fin m → ZMod q) (hd : ∀ i, (LatticeCrypto.centeredRepr (d i)).natAbs ≤ B)

def embed (hd : ∀ i, (LatticeCrypto.centeredRepr (d i)).natAbs ≤ B)
    (x : Tickets R) : Tickets (R+B) := fun i ↦
  ⟨(x i).val + ((B : ℤ) - LatticeCrypto.centeredRepr (d i)).toNat,
    by have := hd i; have := (x i).isLt; omega⟩

omit [NeZero q] in
theorem inject : Function.Injective (embed R B d hd) := by
  intro x y h
  funext i
  have ht := congrArg Fin.val (congrFun h i)
  simp only [embed] at ht
  exact Fin.ext (by omega)

theorem translate (x : Tickets R) : d + errors (R+B) (embed R B d hd x) = errors R x := by
  funext i
  have hi : (↑(embed R B d hd x i).val : ℤ) =
      (x i).val + (B : ℤ) - LatticeCrypto.centeredRepr (d i) := by
    have := hd i
    simp only [embed]
    omega
  have he := congrArg (Int.cast : ℤ → ZMod q) hi
  push_cast at he
  rw [← LatticeCrypto.centeredRepr_intCast] at he
  simp only [Pi.add_apply, errors, UniformInterval.value, he, Nat.cast_add]
  abel

theorem ratio (h : 2*m*B ≤ R) :
    (Fintype.card (Tickets (R+B)):ℝ) ≤ 2 * (Fintype.card (Tickets R):ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  let x : ℝ := 2*R+1
  let y : ℝ := 2*(R+B)+1
  have hy : 0 < y := by unfold y; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hb : -2 ≤ x/y - 1 := by linarith [div_nonneg hx hy.le]
  have he := one_add_mul_le_pow hb m
  rw [show 1 + (x/y - 1) = x/y by ring, div_pow] at he
  have hm : 2*(m:ℝ)*B ≤ R := by exact_mod_cast h
  have ht : (1:ℝ)/2 ≤ 1 + m*(x/y-1) := by
    field_simp
    unfold x y
    linarith
  have hh := (le_div_iff₀ (pow_pos hy m)).mp (ht.trans he)
  change y^m ≤ 2*x^m
  linarith

theorem dominate (h : 2*m*B ≤ R) (K : Vec → ProbComp Bool)
    (hd : ∀ i, (LatticeCrypto.centeredRepr (d i)).natAbs ≤ B) :
    (Pr[= true | ProbComp.sampleIID m (UniformInterval.draw q R) >>= K]).toReal ≤
      2 * (Pr[= true | ProbComp.sampleIID m (UniformInterval.draw q (R+B)) >>=
        fun e ↦ K (d + e)]).toReal := by
  rw [← probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq (law R) K),
      ← probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
        (law (R+B)) (fun e ↦ K (d + e)))]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal]
  let F := fun y : Tickets (R+B) ↦ (Pr[= true | K (d + errors (R+B) y)]).toReal
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image (embed R B d hd)))
    (f := F) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  rw [Finset.sum_image (inject R B d hd).injOn] at hs
  simp only [F, translate] at hs
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul hs (ratio (m := m) R B h) (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans ?_
  exact le_of_eq (by ring)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
