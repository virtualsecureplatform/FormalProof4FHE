import FormalProof4FHE.LWE.GSWOneCircularRecycle

/-! # Joint simulation from a retained table of small phases -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Recycle
open GSWSelfKey Reduction GSWTranscriptCompiler TFHE.NoiseBounds

variable {q n r m : ℕ} [NeZero q] (C : Compiler (ZMod q) n r m)
  (F : Target q n m) (R rounds : ℕ)
local notation "Wide" => UniformInterval.sample q R rounds
local notation "Raw" => BatchTranscript (ZMod q) n m

def assemble (X : BatchTranscript (ZMod q) n r) (Y : Raw) :=
  NoiseFlooding.flood Wide (simulate C (X,Y)).2

def generate (X : BatchTranscript (ZMod q) n r) : ProbComp Raw := do
  let c ← $ᵗ Coins r m
  assemble C R rounds X (recycle X c)

variable (s : Fin n → Bool) (f : Vec q r)
local notation "S" => binaryEmbed s

def post (A : Table (Vec q n) r) (U : Table (Vec q n) m) :=
  emit F s (rows U - (C (encode S A f)).1) <$> ProbComp.sampleIID m Wide

theorem post_law :
    evalDist (do
      let A ← $ᵗ Table (Vec q n) r
      let U ← $ᵗ Table (Vec q n) m
      post C F R rounds s f A U) = evalDist (draw F R rounds s 0) := by
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Table (Vec q n) r) (by simp)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  let E := rows.trans (Equiv.subRight (C (encode S A f)).1)
  unfold draw
  simp only [zero_add, post, map_eq_bind_pure_comp, Function.comp_def]
  exact evalDist_bind_bijective_uniform_cross E E.bijective
    (fun B ↦ ProbComp.sampleIID m Wide >>= fun e ↦ pure (emit F s B e))

theorem assemble_le (A : Table (Vec q n) r) (c : Coins r m) (B T : ℕ)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ B)
    (ht : ¬bad C F T (s, encode S A f, 0)) :
    tvDist (assemble C R rounds (encode S A f) (recycle (encode S A f) c))
      (post C F R rounds s f A (mix A c)) ≤ loss m R rounds (r*B + T) := by
  let X := encode S A f
  let d := mix f c + Reduction.residual C F (s, X, 0)
  let P := emit F s (rows (mix A c) - (C X).1)
  have he : assemble C R rounds X (recycle X c) =
      P <$> (do let e ← ProbComp.sampleIID m Wide; pure (d + e)) := by
    unfold X
    rw [encode_mix]
    simp only [assemble, NoiseFlooding.flood, simulate, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind, P, emit, d, Reduction.residual, X, encode, batch, vecMul_sub]
    congr 1
    funext e
    congr 2
    abel
  rw [he]
  refine (tvDist_map_le P _ _).trans ?_
  have hiid := FiniteProduct.tvDist_add_fin_mOfFn_le_sum m Wide d
  simp only [map_eq_bind_pure_comp, Function.comp_def] at hiid
  refine hiid.trans ?_
  refine le_trans (b := ∑ _ : Fin m,
    (((r*B+T : ℕ) : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds)) ?_ (by simp [loss, mul_add])
  refine Finset.sum_le_sum fun i _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hi : (LatticeCrypto.centeredRepr (d i)).natAbs ≤ r * B + T :=
    (centeredRepr_add_natAbs_le _ _).trans
      (Nat.add_le_add (mix_bound f B hf c i) (Nat.le_of_not_gt (fun h ↦ ht ⟨i,h⟩)))
  gcongr

theorem real_le (B T : ℕ)
    (hf : ∀ j, (LatticeCrypto.centeredRepr (f j)).natAbs ≤ B)
    (ht : ∀ A, ¬bad C F T (s, encode S A f, 0)) :
    tvDist (do
        let A ← $ᵗ Table (Vec q n) r
        generate C R rounds (encode S A f))
      (draw F R rounds s 0) ≤
      loss m R rounds (r*B + T) + cost r m (Fintype.card (Vec q n)) := by
  unfold tvDist
  rw [← post_law C F R rounds s f]
  refine (tvDist_triangle _ _ _).trans (add_le_add ?_ (hash (post C F R rounds s f)))
  apply tvDist_bind_left_le_const'
  intro A
  apply tvDist_bind_left_le_const'
  intro c
  exact assemble_le C F R rounds s f A c B T hf (ht A)

end FormalProof4FHE.LWE.GSWOneCircular.Recycle
