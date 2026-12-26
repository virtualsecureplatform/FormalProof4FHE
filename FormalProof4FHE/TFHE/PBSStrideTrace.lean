module
public import FormalProof4FHE.TFHE.PBSStrideMargin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (R : RingTape)
  {u v : Vector}

theorem offsets_same (a b : Bool) (i : Fin 511) (h : Same u v) :
    offsets a b s u i = offsets a b s v i := by
  unfold Same at h
  simp only [offsets,lift,h]

theorem angles_same (j : Fin 2048) (h : Same u v) :
    angle (reference s u j (keyErrors r) t).addr = angle (reference s v j (keyErrors r) t).addr := by
  funext i
  rw [angle,angle,(ref_repr s t r u j).mask,(ref_repr s t r v j).mask]
  exact h i

/-- Equality of all rounded angles, retaining the carry to 2048,
preserves the full ciphertext and both projected noise functionals. -/
theorem trace_same (j : Fin 2048) (h : Same u v) :
    let p := reference s u j (keyErrors r) t
    let q := reference s v j (keyErrors r) t
    p.state R stock.n = q.state R stock.n ∧ Direct.score p R = Direct.score q R ∧
      diff p R = diff q R ∧ ∀ x, brValue p R x = brValue q R x := by
  intro p q
  have hp := ref_repr s t r u j
  have hq := ref_repr s t r v j
  have ha : angle p.addr = angle q.addr := angles_same s t r j h
  have hn (i : RoundIdx) : nearest (p.addr.mask i) (stock.lowBits-11) =
      nearest (q.addr.mask i) (stock.lowBits-11) := congrFun ha i
  have hc : cell p = cell q := (pilot_cell s u j _ t rfl).trans (pilot_cell s v j _ t rfl).symm
  have hk : p.addr.key = q.addr.key := hp.key.trans hq.key.symm
  have hh : p.s.highKey = q.s.highKey := hp.high.trans hq.high.symm
  have hs (k : ℕ) (hle : k ≤ stock.n) : p.state R k = q.state R k := by
    induction k with
    | zero => rw [Trial.state_zero,Trial.state_zero]; exact start_eq p q (hp.lut.trans hq.lut.symm) hc
    | succ k ih =>
      let i : RoundIdx := ⟨k,hle⟩
      refine (p.state_step R i).trans (Eq.trans ?_ (q.state_step R i).symm)
      have hi : p.state R i.val = q.state R i.val := ih (by omega)
      rw [hi]
      exact (hp.step i _ _).trans ((Circuit.same_step s t r p.addr q.addr
        ha hk i _ _).trans (hq.step i _ _).symm)
  have hd : diff p R = diff q R := by
    funext i
    simp only [diff,difference,hn,hs i.val i.isLt.le]
  have ht (i : RoundIdx) : p.addr.target (i.val+1) = q.addr.target (i.val+1) := by
    simp only [AddressData.target,AddressData.shift,hn,hk]
  have he : score p R = score q R := by
    unfold score
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    let term (key : Index → ℤ) (k : RoundIdx → Bool) (u : Stored) (v : ℤ) :=
      ((signs key (k i) v j : ℝ) *
        roundingError (gathered u v j) (32-stock.levels*stock.bgBits) / 2^32)
    change term p.s.highKey p.addr.key (diff p R i) (p.addr.target (i.val+1)) =
      term q.s.highKey q.addr.key (diff q R i) (q.addr.target (i.val+1))
    rw [hk,hd,ht,hh]
  refine ⟨hs _ le_rfl,he,hd,fun x => ?_⟩
  unfold brValue
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  let z := (finProdFinEquiv (m := stock.n) (n := width stock)).symm ⟨j,hj'⟩
  let w := (enumerate stock).symm z.2
  let val (a : Trial) := rowWeight (decompose stock.bgBits stock.levels (diff a R z.1))
    w.1 w.2.1 (a.addr.target (z.1.val+1)) w.2.2
  simp only [Setup.multiplier,dite_eq_left hj']
  change (val p:ℝ) * _ = (val q:ℝ) * _
  unfold val
  rw [hd,ht]

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
