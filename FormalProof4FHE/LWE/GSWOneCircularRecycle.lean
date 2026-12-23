import FormalProof4FHE.LWE.GSWOneCircularSingleScaleFamily
import FormalProof4FHE.Probability.SeededProductTV

/-! # Reusing the quadratic samples to supply the ordinary masks -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Recycle
open GSWSelfKey Reduction TFHE.NoiseBounds

abbrev Vec (q n : ℕ) := Fin n → ZMod q
abbrev Table (G : Type) (r : ℕ) := Fin r → G
abbrev Coins (r m : ℕ) := Fin m → Fin r → Bool

variable {q n r m : ℕ} [NeZero q]

def mix {G : Type} [AddCommMonoid G] (A : Table G r) (c : Coins r m) : Table G m :=
  fun i ↦ LeftoverHash.binarySubsetSum A (c i)

noncomputable def cost (r m : ℕ) (N : ℝ) := m * (Real.sqrt (N / 2^r) / 2)

theorem hash {G B : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
    [SampleableType G] (K : Table G r → Table G m → ProbComp B) :
    tvDist (do
        let A ← $ᵗ Table G r
        let c ← $ᵗ Coins r m
        K A (mix A c))
      (do
        let A ← $ᵗ Table G r
        let U ← $ᵗ Table G m
        K A U) ≤ cost r m (Fintype.card G) := by
  have h := SeededProductTV.leftover_hash_columns_postprocess
    (LeftoverHash.binarySubsetSum (D := Fin r) (G := G))
    LeftoverHash.binarySubsetSum_isTwoUniversal m (fun x ↦ K x.1 x.2)
  unfold tvDist at h ⊢
  rw [evalDist_bind, SeededProductTV.evalDist_hashedColumns_eq_uniform_tape, ← evalDist_bind,
    evalDist_bind (SeededProductTV.idealColumns _),
    SeededProductTV.evalDist_idealColumns_eq_uniform_tape, ← evalDist_bind] at h
  simpa only [SeededProductTV.joint, bind_assoc, pure_bind, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, cost, mix, Coins, Table] using! h

def rows : Table (Vec q n) r ≃ Matrix (Fin n) (Fin r) (ZMod q) where
  toFun A i j := A j i
  invFun A j i := A i j
  left_inv _ := rfl
  right_inv _ := rfl

def batch (A : Table (Vec q n) r) (b : Vec q r) : BatchTranscript (ZMod q) n r :=
  (rows A, b)

def encode (s : Vec q n) (A : Table (Vec q n) r) (f : Vec q r) :=
  batch A (vecMul s (rows A) + f)

def recycle (X : BatchTranscript (ZMod q) n r) (c : Coins r m) :=
  batch (mix (rows.symm X.1) c) (mix X.2 c)

omit [NeZero q] in
theorem encode_mix (s : Vec q n) (A : Table (Vec q n) r) (f : Vec q r) (c : Coins r m) :
    recycle (encode s A f) c = encode s (mix A c) (mix f c) := by
  unfold recycle encode batch
  simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
  funext i
  change (∑ j, if c i j then dotProduct s (A j) + f j else 0) =
    dotProduct s (∑ j, if c i j then A j else 0) + ∑ j, if c i j then f j else 0
  rw [dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases c i j <;> simp

theorem mix_bound (f : Vec q r) (B : ℕ)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ B) (c : Coins r m) (i : Fin m) :
    (LatticeCrypto.centeredRepr (mix f c i)).natAbs ≤ r * B := by
  unfold mix LeftoverHash.binarySubsetSum
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin r, B) (Finset.sum_le_sum ?_) (by simp)
  intro j _
  cases c i j <;> simp [hf]
  simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le B)

end FormalProof4FHE.LWE.GSWOneCircular.Recycle
