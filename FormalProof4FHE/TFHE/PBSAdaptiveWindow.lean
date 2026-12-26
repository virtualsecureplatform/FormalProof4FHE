module
public import FormalProof4FHE.TFHE.PBSAdaptiveAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] {m : NoiseModel p u μ}

namespace Triple

def Near (a b : Bool) (idx : ℤ) :=
  ∃ z : ℤ, |(idx+2048*z)*2^21 - Gate.nand.center a b| < 2^29

theorem address_near {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hin : Within z (Gate.nand.center a b) (2/42))
    (hr : |m.ks.partialSum (ksTerms p) x| < 1/8 - (Wide.budget p:ℝ))
    (hs : |∑ i, (m.addr x).term i| ≤ 1200/65536)
    : Near a b (m.addr x).index := by
  obtain ⟨e,hm,he⟩ := hin
  have ha : |m.addressError x + (e:ℝ)/2^32| < 1/8 := by
    have h := add_le_add (modSwitch_remainder (m.addr x)) hs
    have ht := abs_add_le (modSwitchError (m.addr x) - ∑ i, (m.addr x).term i) (∑ i, (m.addr x).term i)
    rw [sub_add_cancel] at ht
    simp only [NoiseModel.addressError,add_assoc]
    refine (abs_add_le _ _).trans_lt ?_
    apply add_lt_of_lt_sub_right
    refine hr.trans_le (sub_le_sub_left ?_ _)
    unfold Wide.budget
    push_cast
    rw [← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (switchError_le _) (ht.trans h))) (he.le.trans (by norm_num)))
  obtain ⟨i,hi⟩ := l.index hp x
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp hm
  have hj' := congrArg (fun z : ℤ => (z:ℝ)) hj
  push_cast at hj'
  have hv : SamePhase ((Gate.nand.center a b:ℝ)/2^32 + (m.addressError x + (e:ℝ)/2^32))
      (((m.addr x).index:ℝ)/2048) := by
    refine ⟨i+j,?_⟩
    push_cast
    linarith only [hi,hj']
  obtain ⟨z,hz⟩ := hv
  refine ⟨z,?_⟩
  rw [abs_lt] at ha ⊢
  exact_mod_cast (show -((2:ℝ)^29) < (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b ∧
    (((m.addr x).index:ℝ) + 2048*z)*2^21 - Gate.nand.center a b < 2^29 by
    constructor <;> linarith only [ha,hz])

theorem output_at (allowance radius : ℚ) {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hn : Near a b (m.addr x).index)
    (hr : |m.br.partialSum (brTerms p) x| < 1/8 - (outputBudget p u allowance radius:ℝ))
    (hg : |∑ i, projection m.rotation i x| < (allowance:ℝ)) :
    Within (l.word x).val (encodeWord (Gate.nand.truth a b)) (radius:ℝ) := by
  have ho : |m.outputError x| < (radius:ℝ) := by
    have h1 := rotation_remainder (m.rotation x)
    rw [Fintype.sum_prod_type] at h1
    change |rotationError (m.rotation x) - ∑ i, projection m.rotation i x| ≤ _ at h1
    have h2 := abs_sub_abs_le_abs_sub (rotationError (m.rotation x)) (∑ i, projection m.rotation i x)
    have hb := hr
    unfold outputBudget at hb
    push_cast at hb
    unfold NoiseModel.outputError
    linarith only [hb,h1,h2,hg,abs_add_le (m.br.partialSum (brTerms p) x) (rotationError (m.rotation x))]
  obtain ⟨z,hz⟩ := hn
  have hv : readBit positive (m.addr x).index = Gate.nand.truth a b := by
    rw [← readBit_periodic positive _ z]
    exact Gate.nand.window a b _ hz
  obtain ⟨k,hk⟩ := (l.br x).finish (valid_precisions hp).2
  let bit := Gate.nand.truth a b
  change encode (readBit positive (m.addr x).index) + m.outputError x =
    ((l.word x).val : ℝ) / 2^32 + k at hk
  rw [hv, show encode bit = (encodeWord bit:ℝ)/2^32 by
    cases bit <;> norm_num [encodeWord,encode]] at hk
  refine ⟨(l.word x).val - encodeWord bit + k*2^32, ?_, ?_⟩
  · dsimp [bit]; rw [Int.ModEq]; omega
  · push_cast
    convert ho using 2
    linarith only [hk]

theorem output_near {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hn : Near a b (m.addr x).index)
    (hr : |m.br.partialSum (brTerms p) x| < 1/8 - (outputBudget p u Wide.lim.wide (1/42):ℝ))
    (hg : |∑ i, projection m.rotation i x| < (Wide.lim.wide:ℝ)) :
    Within (l.word x).val (encodeWord (Gate.nand.truth a b)) (1/42) := by
  have h := output_at Wide.lim.wide (1/42) a b l hp x hn hr hg
  push_cast at h
  exact h

def offsets (a b : Bool) (s : Setup stock) (v : Vector) (i : Fin 511) : Fin 2048 :=
  let m := ∑ k : RoundIdx, (if s.key k then (1:ℤ) else 0) * nearest (lift v k) 5
  ((-(Gate.nand.center a b / 2^21 - 255 + (i.val:ℤ) + m) : ℤ) : Fin 2048)

theorem near_cell (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Bool)
    {v : Vector} {q : Trial} (h : Represents s t r v q) (hn : Near a b q.addr.index) :
    ∃ i, cell q = offsets a b s v i := by
  obtain ⟨z,hz⟩ := hn
  have hc : Gate.nand.center a b % 2^21 = 0 := by cases a <;> cases b <;> decide +kernel
  let d := q.addr.index + 2048*z - Gate.nand.center a b / 2^21 + 255
  rw [abs_lt] at hz
  have hd : 0 ≤ d ∧ d < 511 := by unfold d; omega
  refine ⟨⟨d.toNat,by omega⟩,?_⟩
  have aux (c n m : ℤ) (hd : 0 ≤ n-m+2048*z-c+255) :
      ((-n:ℤ):Fin 2048) =
        ((-(c-255+(((n-m+2048*z-c+255).toNat):ℤ)+m):ℤ):Fin 2048) := by
    rw [Int.toNat_of_nonneg hd]
    apply Fin.ext
    rw [Fin.val_intCast,Fin.val_intCast]
    norm_num
    omega
  unfold d at *
  simp only [offsets,cell,AddressData.index,show stock.lowBits-11 = 5 by rfl,h.mask,h.key] at hd ⊢
  exact aux _ _ _ hd.1
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
