import FormalProof4FHE.LWE.GSWOneCircularRecycleReal

/-! # Recycled mask and body under uniform input -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Recycle
open GSWTranscriptCompiler Reduction

variable {q n r m : ℕ} [NeZero q]

abbrev Col (q n : ℕ) := Vec q n × ZMod q

def pack : Table (Col q n) r ≃ BatchTranscript (ZMod q) n r where
  toFun X := batch (fun i ↦ (X i).1) (fun i ↦ (X i).2)
  invFun Y i := (fun j ↦ Y.1 j i, Y.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero q] in
theorem pack_mix (X : Table (Col q n) r) (c : Coins r m) :
    pack (mix X c) = recycle (pack X) c := by
  simp only [pack, Equiv.coe_fn_mk, recycle, batch, Equiv.symm_apply_apply, mix,
    LeftoverHash.binarySubsetSum, Prod.fst_sum, Prod.snd_sum]
  simp [apply_ite Prod.fst, apply_ite Prod.snd]
  exact ⟨rfl, rfl⟩

variable (C : Compiler (ZMod q) n r m) (R rounds : ℕ)

theorem ideal_law :
    evalDist (do
      let X ← $ᵗ Table (Col q n) r
      let U ← $ᵗ Table (Col q n) m
      assemble C R rounds (pack X) (pack U)) =
    evalDist ($ᵗ BatchTranscript (ZMod q) n m) := by
  let E := (Equiv.prodCongr pack pack).trans
    (GSWQuadraticPreimage.splitEquiv (ZMod q) n r m).symm
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product
      (first := Table (Col q n) r) (second := Table (Col q n) m))
    (fun x ↦ assemble C R rounds (pack x.1) (pack x.2))
  simp only [bind_assoc, pure_bind] at h
  refine h.trans (Eq.trans ?_ (uniform C R rounds))
  have he (x : Table (Col q n) r × Table (Col q n) m) :
      transform C R rounds (E x) = assemble C R rounds (pack x.1) (pack x.2) := by
    simp only [transform, sourceEquiv, E, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  exact (by simpa only [he] using
    evalDist_bind_bijective_uniform_cross E E.bijective (transform C R rounds))

theorem uniform_le :
    tvDist (($ᵗ BatchTranscript (ZMod q) n r) >>= generate C R rounds)
      ($ᵗ BatchTranscript (ZMod q) n m) ≤ cost r m (Fintype.card (Col q n)) := by
  unfold tvDist
  rw [← evalDist_bind_bijective_uniform_cross pack pack.bijective,
    ← ideal_law C R rounds]
  have h := hash (fun X U ↦ assemble C R rounds (pack X) (pack U))
  simp only [pack_mix] at h
  exact h

end FormalProof4FHE.LWE.GSWOneCircular.Recycle
