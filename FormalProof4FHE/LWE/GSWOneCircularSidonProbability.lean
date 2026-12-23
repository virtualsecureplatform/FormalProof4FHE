import FormalProof4FHE.LWE.GSWOneCircularSidonCount

/-! # The number of distinct corrections needed at each public mask -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Sidon
open Product Reduction GSWSampling

variable {n q r a T : ℕ} [NeZero q] {ι : Type} [Fintype ι]

omit [NeZero q] in
theorem uniform_bound {W : ℕ} (hq : 2*W ≤ q) (ht : 4*T < W) (A : ι → Table q n) :
    Pr[fun s ↦ ∃ i, Good W T (A i) s | $ᵗ Bits n] ≤
      (Fintype.card ι * (Nat.sqrt (3^n) + 1) : ℕ) / (2^n : ℝ≥0∞) := by
  classical
  rw [probEvent_uniformSample, show Fintype.card (Bits n) = 2^n by
    simp [Bits]]
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr
    (menu hq ht A _ (fun _ h ↦ (Finset.mem_filter.mp h).2))) _

theorem success_le (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (H : Builder q n r)
    (A : Matrix (Fin n) (Fin r) (ZMod q) → ι → Table q n)
    (hA : ∀ X, ∃ i, H X = A X.1 i)
    (hq : 2*2^a ≤ q) (ht : 4*T < 2^a) :
    Pr[fun t ↦ ¬miss g p a H T t | tapes χ n r (errorCount g n p)] ≤
      (Fintype.card ι * (Nat.sqrt (3^n) + 1) : ℕ) / (2^n : ℝ≥0∞) := by
  let S := do
    let M ← $ᵗ Matrix (Fin n) (Fin r) (ZMod q)
    let s ← $ᵗ Bits n
    let e ← ProbComp.sampleIID r χ
    let f ← ProbComp.sampleIID (errorCount g n p) χ
    return (s,(M,vecMul (GSWSelfKey.binaryEmbed s) M + e),f)
  have hl : evalDist (tapes χ n r (errorCount g n p)) = evalDist S := by
    simp only [S, tapes, aux, bind_assoc, pure_bind]
    rw [evalDist_bind_bind_swap]
  have hh := probEvent_congr' (p := fun t ↦ ¬miss g p a H T t)
    (q := fun t ↦ ¬miss g p a H T t) (fun _ _ ↦ Iff.rfl) hl
  rw [hh]
  apply probEvent_bind_le_of_forall_le
  intro M _
  refine le_trans ?_ (uniform_bound hq ht (A M))
  apply probEvent_bind_le_probEvent
  intro s _ hs
  apply probEvent_eq_zero_iff.mpr
  intro t ht'
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ht'
  obtain ⟨e,_,f,_,rfl⟩ := ht'
  intro hg
  apply hs
  obtain ⟨i,hi⟩ := hA (M,vecMul (GSWSelfKey.binaryEmbed s) M + e)
  refine ⟨i, ?_⟩
  change Good _ _ (A (M,vecMul (GSWSelfKey.binaryEmbed s) M + e).1 i) s
  rw [← hi]
  intro u v huv
  by_contra! hf
  apply hg
  refine ⟨u,v,huv,?_⟩
  simpa only [err, Nat.cast_pow, Nat.cast_ofNat] using hf

theorem helper_bound (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (H : Builder q n r) (hq : 2*2^a ≤ q) (ht : 4*T < 2^a) :
    Pr[fun t ↦ ¬miss g p a H T t | tapes χ n r (errorCount g n p)] ≤
      (q^r * (Nat.sqrt (3^n) + 1) : ℕ) / (2^n : ℝ≥0∞) := by
  have hb := success_le g p χ H (fun M b ↦ H (M,b)) (fun X ↦ ⟨X.2,rfl⟩) hq ht
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hb

theorem short_batch (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (H : Builder q n r) (hq : 2*2^a ≤ q) (ht : 4*T < 2^a) {b k : ℕ}
    (hn : 5*b ≤ n) (hr : q^r * 2^k ≤ 2^b) :
    Pr[fun t ↦ ¬miss g p a H T t | tapes χ n r (errorCount g n p)] ≤
      2 / (2^k : ℝ≥0∞) := by
  have he : 3^n ≤ (2^(n-b))^2 := by
    let m := n - 5*b
    have heq : n = 5*b + m := by unfold m; omega
    rw [show n-b = 4*b + m by omega]
    conv_lhs => rw [heq]
    rw [pow_add, pow_mul, pow_add, pow_mul, mul_pow, ← pow_mul ((2:ℕ)^4) b 2, Nat.mul_comm b 2, pow_mul ((2:ℕ)^4) 2 b,
      ← pow_mul (2:ℕ) m 2, Nat.mul_comm m 2, pow_mul (2:ℕ) 2 m]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have hh : Nat.sqrt (3^n) + 1 ≤ 2^(n-b) * 2 := by
    have h := Nat.sqrt_le_sqrt he
    rw [Nat.sqrt_eq'] at h
    have : 0 < 2^(n-b) := by positivity
    omega
  have hm : q^r * (Nat.sqrt (3^n) + 1) * 2^k ≤ 2 * 2^n := by
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul hr hh).trans ?_
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : b ≤ n), Nat.mul_comm]
  refine (helper_bound g p χ H hq ht).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hm

end FormalProof4FHE.LWE.GSWOneCircular.Sidon
