import FormalProof4FHE.LWE.GSWOneCircularInterval

/-! # A short projected LWE relation inside a passing interval

Split the coordinates outside the two targets into eight disjoint blocks.
At least one block has small projected mask mass. We can test an independent
LWE body under that block with one quarter of the interval error bound. -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block
open TFHE.NoiseBounds

variable {q n r d : ℕ} [NeZero q]

def mag (x : ZMod q) := (LatticeCrypto.centeredRepr x).natAbs

def phase (P : Projection n r) (y : Fin r → ZMod q) : ZMod q :=
  ∑ j, (P.coeff j : ZMod q) * y j

def mass (X : BatchTranscript (ZMod q) n r) (P : Projection n r) (f : Fin d → Fin n) : ℕ :=
  ∑ i, (mask X P (f i)).natAbs

def small (X : BatchTranscript (ZMod q) n r) (P : Projection n r) (f : Fin d → Fin n)
    (B : ℕ) : Prop := 8 * ((mass X P f : ℤ) + allowance P B) < q

instance (X : BatchTranscript (ZMod q) n r) (P : Projection n r) (f : Fin d → Fin n)
    (B : ℕ) : Decidable (small X P f B) := by unfold small; infer_instance

def select (f : Fin d → Fin n) (A : Matrix (Fin n) (Fin r) (ZMod q)) :
    Matrix (Fin d) (Fin r) (ZMod q) := Matrix.of fun i ↦ A (f i)

variable (X : BatchTranscript (ZMod q) n r) (P : Projection n r)

theorem phase_mask (i : Fin n) :
    phase P (fun j ↦ X.1 i j) = (mask X P i : ZMod q) := by
  simp [mask, phase]

theorem real_small (f : Fin d → Fin n) (B : ℕ) (hs : small X P f B)
    (s : Fin d → Bool) (e : Fin r → ZMod q) (he : ∀ j, mag (e j) ≤ B) :
    8 * mag (phase P (vecMul (GSWSelfKey.binaryEmbed s) (select f X.1) + e)) < q := by
  have hm : mag (phase P (vecMul (GSWSelfKey.binaryEmbed s) (select f X.1))) ≤ mass X P f := by
    have hh : phase P (vecMul (GSWSelfKey.binaryEmbed s) (select f X.1)) =
        ∑ i, GSWSelfKey.binaryEmbed s i * (mask X P (f i) : ZMod q) := by
      simp only [← phase_mask, phase, vecMul, dotProduct, select, Matrix.of_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hh]
    refine (centeredRepr_finset_sum_natAbs_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    cases hi : s i
    · simp only [GSWSelfKey.binaryEmbed, hi, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact (by simpa [mag] using centeredRepr_natCast_natAbs_le (q := q) 0 :
        mag (0 : ZMod q) ≤ 0).trans (Nat.zero_le _)
    · simpa [GSWSelfKey.binaryEmbed, hi] using centeredRepr_intCast_natAbs_le (q := q) (mask X P (f i))
  have hn : (mag (phase P e) : ℤ) ≤ allowance P B := by
    refine le_trans (Int.ofNat_le.mpr (centeredRepr_finset_sum_natAbs_le _ _)) ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h := (centeredRepr_mul_natAbs_le (P.coeff j : ZMod q) (e j)).trans
      (Nat.mul_le_mul (centeredRepr_intCast_natAbs_le _) (he j))
    exact_mod_cast h
  have hadd (x y : Fin r → ZMod q) : phase P (x + y) = phase P x + phase P y := by
    simp [phase, mul_add, Finset.sum_add_distrib]
  rw [hadd]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 8 (centeredRepr_add_natAbs_le _ _)) ?_
  unfold small at hs
  unfold mag at hm hn
  omega

variable (u v : Fin n) (E : ℕ)

omit [NeZero q] in
theorem width :
    upper X P u v E - lower X P u v E =
      (∑ i, |tail X P u v i|) + 2 * allowance P E := by
  have h : (∑ i, |tail X P u v i|) =
      (∑ i, max (tail X P u v i) 0) - ∑ i, min (tail X P u v i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_eq_max_neg]; omega
  unfold upper lower
  rw [h]
  ring

structure Partition (u v : Fin n) (d : ℕ) where
  pos : Fin 8 × Fin d ↪ Fin n
  left : ∀ x, pos x ≠ u
  right : ∀ x, pos x ≠ v

def Partition.atBlock {u v : Fin n} (part : Partition u v d) (b : Fin 8) :=
  fun i ↦ part.pos (b, i)

omit [NeZero q] in
theorem exists_small (part : Partition u v d) (B : ℕ) (hb : 4 * B ≤ E)
    (hp : Pass X P u v E) :
    ∃ b, small X P (part.atBlock b) B := by
  have ht : (∑ b : Fin 8, (mass X P (part.atBlock b) : ℤ)) ≤ ∑ i, |tail X P u v i| := by
    calc
      _ = ∑ x : Fin 8 × Fin d, |tail X P u v (part.pos x)| := by
        rw [Fintype.sum_prod_type]
        simp [mass, Partition.atBlock, tail, part.left, part.right]
      _ = ∑ i ∈ Finset.univ.map part.pos, |tail X P u v i| := by rw [Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ abs_nonneg _)
  have he : 4 * allowance P B ≤ allowance P E := by
    unfold allowance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
  have hw := hp.1
  rw [width] at hw
  by_contra! hn
  have hsum : (∑ _ : Fin 8, (q : ℤ)) ≤
      ∑ b : Fin 8, 8 * ((mass X P (part.atBlock b) : ℤ) + allowance P B) :=
    Finset.sum_le_sum fun b _ ↦ le_of_not_gt (hn b)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  omega

theorem nonzero (hp : Pass X P u v E) : ∃ j, (P.coeff j : ZMod q) ≠ 0 := by
  by_contra! hn
  have hmask (i : Fin n) : (q : ℤ) ∣ mask X P i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← phase_mask]
    simp [phase, hn]
  obtain ⟨a, ha⟩ := hmask u
  obtain ⟨b, hb⟩ := hmask v
  have hh (x y : ℤ) : corner X P u v E x y =
      (-body X P + upper X P u v E) / q + (x*a + y*b) := by
    unfold corner
    rw [ha, hb, show x * ((q : ℤ) * a) + y * (q * b) - body X P + upper X P u v E =
      (-body X P + upper X P u v E) + (x*a + y*b) * q by ring,
      Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne q)]
  have h := hp.2
  simp only [mixed, hh, zero_mul, one_mul] at h
  omega

theorem far (hp : Pass X P u v E) :
    ∃ z : Fin r → ZMod q, q ≤ 4 * mag (phase P z) := by
  obtain ⟨j, hj⟩ := nonzero X P u v E hp
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r → ZMod q))
    (fun y ↦ mag (phase P y)) Finset.univ_nonempty
  refine ⟨z, ?_⟩
  by_contra! h
  let a := LatticeCrypto.centeredRepr (phase P z)
  have ha : 4 * a.natAbs < q := h
  have he : mag (phase P (z + z)) = 2 * a.natAbs := by
    have heq : phase P (z + z) = ((2 * a : ℤ) : ZMod q) := by
      simp only [phase, Pi.add_apply, mul_add, Finset.sum_add_distrib, two_mul, Int.cast_add]
      rw [show (a : ZMod q) = phase P z from (LatticeCrypto.centeredRepr_intCast _).symm]
      rfl
    rw [heq, mag, LatticeCrypto.centeredRepr_intCast_eq _ (by omega) (by omega),
      Int.natAbs_mul]
    rfl
  have hmax := hz (z + z) (Finset.mem_univ _)
  rw [he] at hmax
  have ht := hz (fun i ↦ if i = j then 1 else 0) (Finset.mem_univ _)
  simp [phase, mul_ite] at ht
  change 2 * a.natAbs ≤ a.natAbs at hmax
  change (LatticeCrypto.centeredRepr (P.coeff j : ZMod q)).natAbs ≤ a.natAbs at ht
  have hc : LatticeCrypto.centeredRepr (P.coeff j : ZMod q) = 0 := by omega
  apply hj
  rw [LatticeCrypto.centeredRepr_intCast (P.coeff j : ZMod q), hc, Int.cast_zero]

def reject (f : Fin d → Fin n) (B : ℕ) (y : Fin r → ZMod q) : Prop :=
  small X P f B ∧ q ≤ 8 * mag (phase P y)

instance (f : Fin d → Fin n) (B : ℕ) (y : Fin r → ZMod q) :
    Decidable (reject X P f B y) := by unfold reject; infer_instance

theorem separated (f : Fin d → Fin n) (B : ℕ) (hs : small X P f B)
    (z : Fin r → ZMod q) (hz : q ≤ 4 * mag (phase P z)) (y : Fin r → ZMod q) :
    reject X P f B y ∨ reject X P f B (y + z) := by
  have h : mag (phase P z) ≤ mag (phase P (y + z)) + mag (phase P y) := by
    have he : phase P (y + z) - phase P y = phase P z := by
      simp [phase, mul_add, Finset.sum_add_distrib]
    exact he ▸ centeredRepr_sub_natAbs_le (phase P (y + z)) (phase P y)
  simp only [reject, hs, true_and]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.Carry.Interval.Block
