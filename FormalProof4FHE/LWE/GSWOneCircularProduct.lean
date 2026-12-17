import FormalProof4FHE.LWE.GSWOneCircularBound

/-! # Compile one weighted product per ordered pair into all gadget levels -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Product
open GSWQuadraticPreimageGSW GSWSampling GSWGadget Reduction TFHE.NoiseBounds

abbrev Term (q n : ℕ) := (Fin n → ZMod q) × ZMod q
abbrev Builder (q n r : ℕ) := BatchTranscript (ZMod q) n r → Fin n → Fin n → Term q n

variable {q n r : ℕ} [NeZero q] (params : Parameters q) (p a : ℕ)
  (H : Builder q n r)

def value (s : Fin n → ZMod q) (h : Term q n) := h.2 + dotProduct s h.1

def amplify (d : ℕ) (h : Term q n) : Term q n :=
  if d < a then 0 else ((2 : ZMod q) ^ (d - a) • h.1, (2 : ZMod q) ^ (d - a) * h.2)

def miss (T : ℕ) (t : Tape q n r (errorCount params n p)) : Prop :=
  ∃ i j, i ≠ j ∧ T < (LatticeCrypto.centeredRepr
    (value (GSWSelfKey.binaryEmbed t.1) (H t.2.1 i j) +
      2 ^ a * GSWSelfKey.binaryEmbed t.1 i * GSWSelfKey.binaryEmbed t.1 j)).natAbs

theorem amplify_bound (T d : ℕ) (hscale : 2 ^ (d - a) * T ≤ 2 ^ a)
    (bits : Fin n → Bool) (i j : Fin n) (h : Term q n)
    (hh : (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed bits) h +
      2 ^ a * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)).natAbs ≤ T) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed bits) (amplify a d h) +
      2 ^ d * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)).natAbs ≤ 2 ^ a := by
  unfold amplify
  split
  next hd =>
    have h0 := centeredRepr_natCast_natAbs_le (q := q) 0
    have h1 := (centeredRepr_natCast_natAbs_le (q := q) (2 ^ d)).trans
      (Nat.pow_le_pow_right (by decide) hd.le)
    cases hi : bits i <;> cases hj : bits j <;>
      simp [value, GSWSelfKey.binaryEmbed, hi, hj] at h0 h1 ⊢ <;> omega
  next hd =>
    have hmul := centeredRepr_mul_natAbs_le ((2 : ZMod q) ^ (d - a))
      (value (GSWSelfKey.binaryEmbed bits) h +
        2 ^ a * GSWSelfKey.binaryEmbed bits i * GSWSelfKey.binaryEmbed bits j)
    have hpow : (LatticeCrypto.centeredRepr ((2 : ZMod q) ^ (d - a))).natAbs ≤ 2 ^ (d - a) := by
      simpa using centeredRepr_natCast_natAbs_le (q := q) (2 ^ (d - a))
    refine le_trans (le_of_eq ?_) (hmul.trans ((Nat.mul_le_mul hpow hh).trans hscale))
    congr 2
    have he : (2 : ZMod q) ^ d = 2 ^ (d - a) * 2 ^ a := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    simp only [value, dotProduct_smul, smul_eq_mul, he]
    ring

def control (X : BatchTranscript (ZMod q) n r) (c : Fin (columns params n)) : Term q n :=
  match (fullLayout params n).coordinate c with
  | none => 0
  | some j => if j = encryptedIndex params c then 0 else
    amplify a (GSWSelfKey.selfKeyPosition n params.levels c).2.2.val
      (H X (encryptedIndex params c) j)

def term (X : BatchTranscript (ZMod q) n r) : Fin (errorCount params n p) → Term q n :=
  Fin.addCases (fun _ ↦ 0) (control params a H X)

def compiler : GSWTranscriptCompiler.Compiler (ZMod q) n r (errorCount params n p) :=
  fun X ↦ (Layout.affine params n p + Matrix.of (fun i c ↦ (term params p a H X c).1 i),
    fun c ↦ (term params p a H X c).2)

theorem column_bound (T : ℕ) (hb : params.base = 2)
    (hs : ∀ d : Fin params.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (t : Tape q n r (errorCount params n p)) (ht : ¬miss params p a H T t)
    (c : Fin (errorCount params n p)) :
    (LatticeCrypto.centeredRepr (value (GSWSelfKey.binaryEmbed t.1) (term params p a H t.2.1 c) -
      Layout.cross params n p (GSWSelfKey.binaryEmbed t.1) c)).natAbs ≤ 2 ^ a := by
  have hz : (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 2 ^ a := by
    exact (by simpa using centeredRepr_natCast_natAbs_le (q := q) 0 :
      (LatticeCrypto.centeredRepr (0 : ZMod q)).natAbs ≤ 0).trans (Nat.zero_le _)
  unfold term Layout.cross errorCount
  refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) c
  · simpa [value] using hz
  simp only [Fin.addCases_right, control]
  unfold quadratic
  cases hc : (fullLayout params n).coordinate k with
  | none => simpa [value, mulVec, dotProduct] using hz
  | some j =>
    by_cases hj : j = encryptedIndex params k
    · simpa [hj, value, mulVec, dotProduct] using hz
    have he := amplify_bound a T _ (hs (GSWSelfKey.selfKeyPosition n params.levels k).2.2)
      t.1 (encryptedIndex params k) j (H t.2.1 (encryptedIndex params k) j)
      (Nat.le_of_not_gt fun h ↦ ht ⟨_, _, Ne.symm hj, h⟩)
    refine le_trans (le_of_eq ?_) he
    congr 2
    simp [hj, mulVec, dotProduct, mul_ite, fullLayout, GSWSelfKey.selfKeyLayout,
      TFHE.Gadget.Base.gadget, hb]
    ring


theorem failure_le (T E : ℕ) (hb : params.base = 2)
    (hs : ∀ d : Fin params.levels, 2 ^ (d.val - a) * T ≤ 2 ^ a)
    (χ : ProbComp (ZMod q))
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    Pr[bad (compiler params p a H) (target params n p) (E + 2 ^ a) |
      tapes χ n r (errorCount params n p)] ≤
    Pr[miss params p a H T | tapes χ n r (errorCount params n p)] := by
  apply probEvent_mono
  intro t ht hbad
  by_contra hmiss
  obtain ⟨i, hi⟩ := hbad
  have he : (LatticeCrypto.centeredRepr (t.2.2 i)).natAbs ≤ E := by
    simp only [tapes, aux, bind_assoc, pure_bind, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨bits, _, A, _, e, _, f, hf, rfl⟩ := ht
    exact hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i)
  apply hi.not_ge
  have hc := column_bound params p a H T hb hs t hmiss i
  refine le_trans (le_of_eq ?_) ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add he hc))
  congr 2
  simp only [Reduction.residual, compiler, target, vecMul_add, Pi.add_apply, Pi.sub_apply, value]
  simp only [vecMul,
    Matrix.of_apply]
  abel

open RecursiveQuadraticParameters in
theorem scale_bound (k : ℕ) (hk : 3 ≤ k) (d : Fin (scale k ^ 2)) :
    2 ^ (d.val - (scale k ^ 2 - 2 * scale k)) * 2 ^ (scale k ^ 2 - 4 * scale k) ≤
      2 ^ (scale k ^ 2 - 2 * scale k) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have : 4 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega


/-- No independence between pairs is used. The event for each pair
quantifies over a single shared helper transcript. -/
theorem miss_le (T : ℕ) (χ : ProbComp (ZMod q)) (η : ENNReal)
    (h : ∀ i j : Fin n, i ≠ j →
      Pr[fun t ↦ T < (LatticeCrypto.centeredRepr
        (value (GSWSelfKey.binaryEmbed t.1) (H t.2.1 i j) +
          2 ^ a * GSWSelfKey.binaryEmbed t.1 i * GSWSelfKey.binaryEmbed t.1 j)).natAbs |
        tapes χ n r (errorCount params n p)] ≤ η) :
    Pr[miss params p a H T | tapes χ n r (errorCount params n p)] ≤
      ((n * (n - 1) : ℕ) : ENNReal) * η := by
  classical
  let event := fun i j (t : Tape q n r (errorCount params n p)) ↦
    T < (LatticeCrypto.centeredRepr
      (value (GSWSelfKey.binaryEmbed t.1) (H t.2.1 i j) +
        2 ^ a * GSWSelfKey.binaryEmbed t.1 i * GSWSelfKey.binaryEmbed t.1 j)).natAbs
  let s := tapes χ n r (errorCount params n p)
  let other := fun i : Fin n ↦ Finset.univ.erase i
  let row := fun i t ↦ ∃ j ∈ other i, event i j t
  refine le_trans ?_ ((probEvent_exists_finset_le_sum Finset.univ s row).trans ?_)
  · apply probEvent_mono''
    rintro t ⟨i, j, hij, he⟩
    exact ⟨i, Finset.mem_univ _, j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩, he⟩
  calc
    _ ≤ ∑ i : Fin n, ∑ _ ∈ other i, η := by
      refine Finset.sum_le_sum fun i _ ↦ (probEvent_exists_finset_le_sum (other i) s (event i)).trans ?_
      exact Finset.sum_le_sum fun j hj ↦ h i j (Finset.mem_erase.mp hj).1.symm
    _ = _ := by simp [other, Finset.card_erase_of_mem, nsmul_eq_mul, mul_assoc]

end FormalProof4FHE.LWE.GSWOneCircular.Product
