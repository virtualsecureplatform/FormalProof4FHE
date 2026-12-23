module
public import FormalProof4FHE.TFHE.PBSAdaptivePilot
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory

def brValue (p : Trial) (R : RingTape) (x : Tape stock) :=
  let z := withRing p.s R
  ∑ i ∈ Finset.range (brTerms stock),
    ((z.multiplier (backend p.t z) p.center p.lut p.x i):ℝ) * Energy.noise i x

def capOK (p : Trial) (R : RingTape) :=
  ¬ ((∃ i j, 512000 < Energy.row j (diff p R i false)) ∨
     (∃ i j, 512000 < Energy.row j (diff p R i true)))

variable (s : Setup stock) (t : Twiddles) (r : RowWords) {v : Vector} {p q : Trial}

theorem same_path (hp : Represents s t r v p) (hq : Represents s t r v q)
    (hc : cell p = cell q) (R : RingTape) (x : Tape stock) :
    brValue p R x = brValue q R x ∧ (capOK p R ↔ capOK q R) := by
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  have hl := hp.lut.trans hq.lut.symm
  have step (i : RoundIdx) (old : Stored) (w : Block) : p.step i old w = q.step i old w :=
    (hp.step i old w).trans ((advance_eq s t r p.addr q.addr ha hk i old w).trans
      (hq.step i old w).symm)
  have hs (k : ℕ) (hle : k ≤ stock.n) : p.state R k = q.state R k := by
    induction k with
    | zero => rw [Trial.state_zero,Trial.state_zero]; exact start_eq p q hl hc
    | succ k ih =>
      let i : RoundIdx := ⟨k,hle⟩
      refine (p.state_step R i).trans (Eq.trans ?_ (q.state_step R i).symm)
      have hi : p.state R i.val = q.state R i.val := ih (by omega)
      rw [hi]
      exact step i _ _
  have hd : diff p R = diff q R := by
    funext i
    simp only [diff,difference,ha,hs i.val i.isLt.le]
  have ht (i : RoundIdx) : p.addr.target (i.val+1) = q.addr.target (i.val+1) := by
    simp only [AddressData.target,AddressData.shift,ha,hk]
  refine ⟨?_,by unfold capOK; rw [hd]⟩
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

theorem ref_repr (v : Vector) (j : Fin 2048) :
    Represents s t r v (reference s v j (keyErrors r) t) :=
  ⟨rfl,pilot_mask s v j _,rfl,rfl,fun _ _ _ => rfl⟩

theorem actual_sum (x : Tape stock) (hx : x none = 0) (R : RingTape) (W : SwitchMasks)
    (hk : FitsKey joint s) (ct : Cipher) :
    (program s t R W hk ct).noise.br.partialSum (brTerms stock) x =
      brValue (trial (withRing s R) t (raw x) ct W) R x := by
  unfold trial
  rw [raw_eq x hx]
  change (0:ℝ) + _ = _
  rw [zero_add]
  rfl

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
