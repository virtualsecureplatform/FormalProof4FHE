import FormalProof4FHE.LWE.GSWOneCircularElimination
import FormalProof4FHE.LWE.GSWOneCircularPivot

/-! # Weighted corrections on the target grid disclose a short list

For a public correction whose entries are multiples of W, any residual
strictly smaller than W is zero. Division at the integer level leaves
an affine product identity modulo two even when W is a nonunit. -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Grid
open Product Elimination

variable {q n r W : ℕ} [NeZero q] [NeZero W]

def parity (hw : W * 2 ∣ q) : ZMod q →+* Bit :=
  ZMod.castHom (dvd_trans (dvd_mul_left 2 W) hw) Bit

omit [NeZero W] [NeZero q] in
theorem map_bit (π : ZMod q →+* Bit) (s : Fin n → Bool) (i : Fin n) :
    π (GSWSelfKey.binaryEmbed s i) = GSWSelfKey.binaryEmbed s i := by
  cases hi : s i <;> simp [GSWSelfKey.binaryEmbed, hi]

theorem cancel_weight (hw : W * 2 ∣ q) (x : ZMod q) (h : (W : ZMod q) * x = (0 : ZMod q)) :
    parity hw x = 0 := by
  have hd : q ∣ W * x.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact h
  have he := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos W) (dvd_trans hw hd)
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr he

def scaled (W : ℕ) (d : Term q n) : Term q n :=
  ((W : ZMod q) • d.1, (W : ZMod q) * d.2)

def line (hw : W * 2 ∣ q) (d : Term q n) : Form n :=
  Fin.cons (-(parity hw d.2)) (fun i ↦ -(parity hw (d.1 i)))

omit [NeZero W] [NeZero q] in
theorem eval_line (hw : W * 2 ∣ q) (d : Term q n) (s : Fin n → Bool) :
    evaluate s (line hw d) = -parity hw (value (GSWSelfKey.binaryEmbed s) d) := by
  simp [evaluate, line, value, dotProduct, map_sum, map_bit, add_comm]

theorem exact_product (hw : W * 2 ∣ q) (s : Fin n → Bool) (i j : Fin n)
    (d : Term q n)
    (h : (LatticeCrypto.centeredRepr
      (value (GSWSelfKey.binaryEmbed s) (scaled W d) +
        (W : ZMod q) * GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j)).natAbs < W) :
    evaluate s (line hw d) = GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j := by
  have he : value (GSWSelfKey.binaryEmbed s) (scaled W d) +
      (W : ZMod q) * GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j =
      (W : ZMod q) * (value (GSWSelfKey.binaryEmbed s) d +
        GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j) := by
    simp only [value, scaled, dotProduct_smul, smul_eq_mul]
    ring
  rw [he] at h
  have hz := cancel_weight hw (value (GSWSelfKey.binaryEmbed s) d +
      GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j)
    (by
      by_contra hn
      exact h.not_ge (Pivot.multiple_gap W (dvd_trans (dvd_mul_right W 2) hw) _
        hn (dvd_mul_right _ _)))
  rw [map_add, map_mul, map_bit, map_bit] at hz
  rw [eval_line]
  exact neg_eq_of_add_eq_zero_right hz

def table (hw : W * 2 ∣ q) (D : Fin n → Fin n → Term q n) : Table n :=
  fun i j ↦ if i = j then Fin.cons 0 (fun l ↦ if i = l then 1 else 0)
    else line hw (D i j)

def candidates (hw : W * 2 ∣ q) (D : Fin n → Fin n → Term q n) : List (List Bool) :=
  prefixes (table hw D) (List.finRange n)

omit [NeZero W] [NeZero q] in
theorem size (hw : W * 2 ∣ q) (D : Fin n → Fin n → Term q n) :
    (candidates hw D).length ≤ n + 1 := prefixes_length _ _

theorem keeps (hw : W * 2 ∣ q) (D : Fin n → Fin n → Term q n) (s : Fin n → Bool)
    (h : ∀ i j, i ≠ j → (LatticeCrypto.centeredRepr
      (value (GSWSelfKey.binaryEmbed s) (scaled W (D i j)) +
        (W : ZMod q) * GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j)).natAbs < W) :
    (List.finRange n).map s ∈ candidates hw D := by
  apply prefixes_keep
  intro i j
  by_cases hij : i = j
  · subst j
    rw [GSWSelfKey.binaryEmbed_idempotent]
    simp [table, evaluate, mul_ite]
  · simpa only [table, ite_eq_right hij] using exact_product hw s i j (D i j) (h i j hij)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem weight_dvd (k : ℕ) (hk : 3 ≤ k) : weight k * 2 ∣ modulus k := by
  unfold weight modulus
  rw [← pow_succ]
  apply pow_dvd_pow
  have : 4 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  have := scale_pos k
  omega

theorem tolerance_lt (k : ℕ) (hk : 3 ≤ k) : tolerance k < weight k := by
  unfold weight tolerance
  apply Nat.pow_lt_pow_right (by decide)
  have : 4 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  have := scale_pos k
  omega

def combine {k r : ℕ} (S : Algorithm k r) : Algorithm k r :=
  fun X ↦ scaled (weight k) (S X)

theorem expand_combine {k r : ℕ} (S : Algorithm k r)
    (X : BatchTranscript (ZMod (modulus k)) (dimension k) r) (i j : Fin (dimension k)) :
    Pair.expand (first k) (second k) (combine S) X i j =
      scaled (weight k) (Pair.expand (first k) (second k) S X i j) := rfl

variable {rows : ℕ → ℕ} (S : ∀ k, Algorithm k (rows k))

def recover (k : ℕ) (X : BatchTranscript (ZMod (modulus k)) (dimension k) (rows k)) :=
  if hk : 3 ≤ k then candidates (weight_dvd k hk) (builder S k X) else []

theorem recover_length (k : ℕ) (X : BatchTranscript (ZMod (modulus k)) (dimension k) (rows k)) :
    (recover S k X).length ≤ dimension k + 1 := by
  unfold recover
  split
  · exact size _ _
  · simp

theorem recover_good (k : ℕ) (hk : 3 ≤ k)
    (t : Reduction.Tape (modulus k) (dimension k) (rows k) (count k))
    (h : ¬miss (native k) (publicSamples k) (cutoff k)
      (builder (fun l ↦ combine (S l)) k) (tolerance k) t) :
    (List.finRange (dimension k)).map t.1 ∈ recover S k t.2.1 := by
  rw [recover, dite_eq_left hk]
  have : NeZero (weight k) := ⟨by unfold weight; positivity⟩
  apply keeps
  intro i j hij
  have he : (LatticeCrypto.centeredRepr
      (value (GSWSelfKey.binaryEmbed t.1) (Pair.expand (first k) (second k) (combine (S k)) t.2.1 i j) +
      2 ^ cutoff k * GSWSelfKey.binaryEmbed t.1 i * GSWSelfKey.binaryEmbed t.1 j)).natAbs ≤
      tolerance k := Nat.le_of_not_gt fun hf ↦ h ⟨i, j, hij, hf⟩
  rw [expand_combine] at he
  simpa only [builder, weight, Nat.cast_pow, Nat.cast_ofNat, cutoff] using he.trans_lt (tolerance_lt k hk)


noncomputable def listFailure (k : ℕ) : ENNReal :=
  Pr[fun x ↦ (List.finRange (dimension k)).map x.1 ∉ recover S k x.2 |
    Pair.instanceDraw (dimension k) (rows k) (narrow k)]

theorem listFailure_le (k : ℕ) (hk : 3 ≤ k) :
    listFailure S k ≤ jointError (fun l ↦ combine (S l)) k := by
  let p := fun x : (Fin (dimension k) → Bool) ×
      BatchTranscript (ZMod (modulus k)) (dimension k) (rows k) ↦
    (List.finRange (dimension k)).map x.1 ∉ recover S k x.2
  have he := probEvent_congr' (p := p) (q := p) (fun _ _ ↦ Iff.rfl)
    (Pair.project_law (Equiv.refl (Fin (dimension k))) (narrow k) (rows k) (count k))
  unfold listFailure
  rw [← he, probEvent_map]
  exact probEvent_mono'' fun t h ↦ Classical.byContradiction fun hm ↦ h (recover_good S k hk t hm)

theorem listFailure_negligible (h : negligible (pairError (fun l ↦ combine (S l)))) :
    negligible (listFailure S) := by
  refine negligible_of_eventuallyLE ?_ (joint_negligible _ h)
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  exact listFailure_le S k hk

end FormalProof4FHE.LWE.GSWOneCircular.Grid
