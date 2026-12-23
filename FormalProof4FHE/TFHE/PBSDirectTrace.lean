module
public import FormalProof4FHE.TFHE.PBSDirectSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
variable (s : Setup stock) (t : Twiddles) (r : RowWords)

def trial (ct : Cipher) (W : SwitchMasks) : Trial :=
  ⟨t,loaded s ct W,Native.phase s ct,keyErrors r,positive⟩

def cell (p : Trial) : Fin 2048 :=
  ((-nearest (p.addr.body - p.addr.correction.tdiv 2) 5 : ℤ) : Fin 2048)

theorem start_eq (p q : Trial) (hl : p.lut = q.lut) (h : cell p = cell q) :
    firstAcc p.lut p.addr = firstAcc q.lut q.addr := by
  rw [hl,firstAcc,firstAcc]
  apply congrArg store
  apply Native.shift_congr
  have he := congrArg Fin.val h
  rw [cell,cell,Fin.val_intCast,Fin.val_intCast] at he
  rw [show stock.lowBits-11 = 5 by rfl]
  norm_num [Int.ModEq] at he ⊢
  omega

theorem advance_eq (a b : AddressData stock) (h : a.mask = b.mask) (hk : a.key = b.key)
    (i : RoundIdx) (old : Stored) (w : Block) :
    Primitive.advance t s (keyErrors r) a i old w =
      Primitive.advance t s (keyErrors r) b i old w := by
  have hd : Fourier.digits a i old = Fourier.digits b i old := by
    funext z
    simp only [Fourier.digits,difference,h]
  simp only [Primitive.advance,cmuxStep,backend,Numerical.backend,Library.numerical,
    Library.error,skip,hd,Fourier.digits,difference,h,hk]
  rfl

def diff (p : Trial) (R : RingTape) (i : RoundIdx) :=
  difference p.addr i (p.state R i.val)

def score (p : Trial) (R : RingTape) :=
  ∑ i, ∑ j, (p.trace R).term (i,j)

def issue (p : Trial) (R : RingTape) :=
  (Wide.lim.wide:ℝ) ≤ |score p R| ∨
  (∃ i j, 512000 < Energy.row j (diff p R i false)) ∨
  (ActiveKey p.s ∧ ∃ i j, 512000 < Energy.row j (diff p R i true))

theorem issue_bound (p : Trial) (hk : FitsKey joint p.s) :
    (𝔼 R, flag (issue p R)) ≤ 5/2^54 := by
  have ha := p.wide_projection (l := Wide.lim) ⟨hk.low,hk.high⟩
  have hb := p.mask_energy45
  have hc : (𝔼 R, flag (ActiveKey p.s ∧ bodyBad (withRing p.s R) p.t p.center p.lut p.x))
      ≤ 1/2^55 := by
    by_cases h : ActiveKey p.s
    · simp only [h,true_and]
      exact p.body_energy45 h
    · simp only [h,false_and,flag_false (not_false),Fintype.expect_const]
      norm_num
  have h := add_le_add ha (add_le_add hb hc)
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib] at h
  refine le_trans ?_ (h.trans (by norm_num))
  apply Finset.expect_le_expect
  intro R _
  refine (flag_union (q := (Wide.lim.wide:ℝ) ≤ |score p R|)
    (r := (∃ i j, 512000 < Energy.row j (diff p R i false)) ∨
      (ActiveKey p.s ∧ ∃ i j, 512000 < Energy.row j (diff p R i true))) id).trans ?_
  exact add_le_add le_rfl (flag_union id)

theorem congr_trace (p q : Trial) (R : RingTape)
    (hl : p.lut = q.lut) (hc : cell p = cell q)
    (ha : p.addr.mask = q.addr.mask) (hk : p.addr.key = q.addr.key)
    (hh : p.s.highKey = q.s.highKey)
    (step : ∀ i old w, p.step i old w = q.step i old w) :
    score p R = score q R ∧ diff p R = diff q R := by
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
  exact ⟨he,hd⟩

theorem congr_issue (p q : Trial) (R : RingTape)
    (hl : p.lut = q.lut) (hc : cell p = cell q)
    (ha : p.addr.mask = q.addr.mask) (hk : p.addr.key = q.addr.key)
    (hh : p.s.highKey = q.s.highKey)
    (step : ∀ i old w, p.step i old w = q.step i old w) :
    issue p R ↔ issue q R := by
  obtain ⟨he,hd⟩ := congr_trace p q R hl hc ha hk hh step
  unfold issue ActiveKey
  rw [he,hd,hh]

theorem trialStep (ct : Cipher) (W : SwitchMasks) (i : RoundIdx) (old : Stored) (w : Block) :
    (trial s t r ct W).step i old w = Primitive.advance t s (keyErrors r) (trial s t r ct W).addr i old w := by rfl


def lift (v : Vector) (i : RoundIdx) : ℤ := (v i).val
set_option maxHeartbeats 20000 in
theorem exact_mask (ct : Cipher) (W : SwitchMasks) :
    (trial s t r ct W).addr.mask = lift (mask s (keyErrors r) ct W) := by
  funext i
  exact (addr_val s (keyErrors r) ct W (some i)).symm

structure Represents (v : Vector) (p : Trial) : Prop where
  lut : p.lut = positive
  mask : p.addr.mask = lift v
  key : p.addr.key = s.key
  high : p.s.highKey = s.highKey
  step : ∀ i old w, p.step i old w = Primitive.advance t s (keyErrors r) p.addr i old w

theorem represents (ct : Cipher) (W : SwitchMasks) :
    Represents s t r (mask s (keyErrors r) ct W) (trial s t r ct W) :=
  ⟨rfl,exact_mask s t r ct W,rfl,rfl,trialStep s t r ct W⟩

theorem issue_eq {v : Vector} {p q : Trial}
    (hp : Represents s t r v p) (hq : Represents s t r v q)
    (hc : cell p = cell q) (R : RingTape) : issue p R ↔ issue q R := by
  have ha := hp.mask.trans hq.mask.symm
  have hk := hp.key.trans hq.key.symm
  refine congr_issue p q R (hp.lut.trans hq.lut.symm) hc ha hk (hp.high.trans hq.high.symm) ?_
  intro i old w
  exact (hp.step i old w).trans ((advance_eq s t r p.addr q.addr ha hk i old w).trans
    (hq.step i old w).symm)
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
