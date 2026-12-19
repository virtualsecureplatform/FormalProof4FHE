module
public import FormalProof4FHE.TFHE.PBSRenewWide
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
open MeasureTheory ProbabilityTheory Words Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock)

def offset (i : Fin 197) : ℤ := (i.val - 98 : ℤ)*2097152

theorem anchor (hk : FitsKey joint s) (i : Fin 197) :
    (experiment rows).real {v | ¬ Within (output t g a b s y (offset i) false v).val
      (encodeWord (g.truth a b)) (1/42)} ≤ 15/2^54 := by
  have he : |((offset i):ℝ)/2^32| ≤ 98/2048 := by
    have h : (i.val:ℝ) ≤ 196 := by exact_mod_cast (show i.val ≤ 196 by omega)
    unfold offset
    push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
  obtain ⟨h₁,h₀⟩ := Bool.and_eq_true _ _ |>.mp (Wide.ok g)
  by_cases h : ActiveKey s
  · have hb := Wide.mode_source t g a b s rows y _ false he h₁ ⟨hk.low,hk.high⟩ (fun _ => h)
      measurePreserving_snd.hasLaw (masks rows) (independent rows)
    simpa only [Wide.lim, Nat.cast_ofNat] using! hb
  have hz := inactive s h
  have hl : lowWeight s.key ≤ 0 := by have := high_split s; omega
  have hb := Wide.mode_source t g a b s rows y _ false he h₀ ⟨hl,hz.le⟩ (by simp)
    measurePreserving_snd.hasLaw (masks rows) (independent rows)
  simpa only [Limits.zeroCase, Wide.lim, Nat.cast_ofNat] using! hb

variable (x : Errors stock) (c : ℤ)

def startBody (d : ℤ) := nearest (s.input d x).body 16

theorem difference_body (d : ℤ) :
    (s.address d x).body ≡ (s.address c x).body + (startBody s x d - startBody s x c) [ZMOD 65536] := by
  change s.switchedState d x (switched stock) none ≡ s.switchedState c x (switched stock) none + _ [ZMOD _]
  generalize switched stock = k
  induction k with
  | zero =>
    change startBody s x d ≡ startBody s x c + _ [ZMOD _]
    rw [add_sub_cancel]
  | succ k ih =>
    unfold Setup.switchedState at *
    rw [states,states]
    split
    · simp only [switchUpdate, show stock.lowBits = 16 by rfl] at ih ⊢
      norm_num only [Int.ModEq, Nat.cast_ofNat, Int.reducePow] at ih ⊢
      omega
    · exact ih

def indexAt (d : ℤ) := nearest ((s.address d x).body - (s.address d x).correction.tdiv 2) 5

theorem index_eq (d : ℤ) :
    indexAt s x d ≡ nearest ((s.address c x).body - (s.address c x).correction.tdiv 2 +
      (startBody s x d - startBody s x c)) 5 [ZMOD 2048] := by
  have hc : (s.address d x).correction = (s.address c x).correction := by
    simp only [AddressData.correction,AddressData.res,fixed_mask]
  unfold indexAt
  rw [hc]
  have h := difference_body s x c d
  norm_num [Int.ModEq,nearest,halfStep] at h ⊢
  omega

/-- A displacement bounded by twice the renewed radius changes the rounded
index by at most 98 cells. Each integer cell shift is realized exactly by
adding a multiple of 2^21 before the two narrowing steps. -/
theorem grid (e : ℤ) (he : |e| ≤ 204522252) :
    ∃ i, indexAt s x (c+e) ≡ indexAt s x (c+offset i) [ZMOD 2048] := by
  let u := (s.address c x).body - (s.address c x).correction.tdiv 2
  let v := c + x none + (∑ i, s.suffixKey i * s.suffixMask i) + (∑ i, s.prefixKey i * s.prefixMask i)
  have hd (d : ℤ) : startBody s x (c+d) - startBody s x c ≡
      nearest (v+d) 16 - nearest v 16 [ZMOD 65536] := by
    norm_num [startBody,Setup.input,v,nearest,halfStep,Int.ModEq]
    omega
  have hi (d : ℤ) : indexAt s x (c+d) ≡ nearest (u + (nearest (v+d) 16 - nearest v 16)) 5 [ZMOD 2048] := by
    refine (index_eq s x c _).trans ?_
    have h := hd d
    change nearest (u + _) 5 ≡ _ [ZMOD _]
    norm_num [nearest,halfStep,Int.ModEq] at h ⊢
    omega
  let k := nearest (u + (nearest (v+e) 16 - nearest v 16)) 5 - nearest u 5
  have hk : -98 ≤ k ∧ k ≤ 98 := by
    norm_num [k,nearest,halfStep,abs_le] at he ⊢
    omega
  let i : Fin 197 := ⟨(k+98).toNat,by omega⟩
  have ho : offset i = k*2097152 := by unfold offset i; simp only; omega
  refine ⟨i,(hi e).trans (Int.ModEq.trans ?_ (hi _).symm)⟩
  rw [ho]
  norm_num [k,Int.ModEq,nearest,halfStep]
  omega

theorem acc_grid (e : ℤ) (he : |e| ≤ 204522252) :
    ∃ i, s.acc (backend t s) (c+e) x positive stock.n =
      s.acc (backend t s) (c+offset i) x positive stock.n := by
  obtain ⟨i,h⟩ := grid s x c e he
  refine ⟨i,?_⟩
  have hf : firstAcc positive (s.address (c+e) x) = firstAcc positive (s.address (c+offset i) x) :=
    congrArg store (Native.shift_congr _ h.neg)
  unfold Setup.acc
  rw [hf]
  refine congrArg (fun f => states _ f stock.n) ?_
  funext j old
  have hd (d : ℤ) : Fourier.digits (s.address d x) j old = Fourier.digits (s.address 0 0) j old := by
    funext z
    simp only [Fourier.digits,difference,fixed_mask]
  simp only [cmuxStep, backend, Numerical.backend,Library.numerical,Library.error,
    skip,hd,Fourier.digits,difference,fixed_mask, show ∀ d, (s.address d x).key = s.key from fun _ => rfl]
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew
