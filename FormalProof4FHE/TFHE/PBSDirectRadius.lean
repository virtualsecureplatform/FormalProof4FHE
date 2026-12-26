module
public import FormalProof4FHE.TFHE.PBSDirectClose
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
variable {p : Params} {u : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [StandardBorelSpace Ω] {m : NoiseModel p u μ}

def rowException (m : NoiseModel p u μ) (x : Ω) :=
  1/8 - (Wide.budget p:ℝ) ≤ |m.ks.partialSum (ksTerms p) x| ∨
  1/8 - (outputBudget p u Wide.lim.wide (1/42):ℝ) ≤ |m.br.partialSum (brTerms p) x|

theorem radius {z : ℤ} (a b : Bool) (l : Lookup m (fun _ => z) positive)
    (hp : valid p = true) (x : Ω)
    (hin : Within z (Gate.nand.center a b) (2/42))
    (hr : ¬ rowException m x)
    (hs : |∑ i, (m.addr x).term i| ≤ 1200/65536)
    (hg : |∑ i, projection m.rotation i x| < (Wide.lim.wide:ℝ)) :
    Within (l.word x).val (encodeWord (Gate.nand.truth a b)) (1/42) := by
  obtain ⟨e,hm,he⟩ := hin
  simp only [rowException,not_or,not_le] at hr
  have ha : |m.addressError x + (e:ℝ)/2^32| < 1/8 := by
    have h := add_le_add (modSwitch_remainder (m.addr x)) hs
    have ht := abs_add_le (modSwitchError (m.addr x) - ∑ i, (m.addr x).term i) (∑ i, (m.addr x).term i)
    rw [sub_add_cancel] at ht
    simp only [NoiseModel.addressError,add_assoc]
    refine (abs_add_le _ _).trans_lt ?_
    apply add_lt_of_lt_sub_right
    refine hr.1.trans_le (sub_le_sub_left ?_ _)
    unfold Wide.budget
    push_cast
    rw [← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (switchError_le _) (ht.trans h))) (he.le.trans (by norm_num)))
  have ho : |m.outputError x| < 1/42 := by
    have h1 := rotation_remainder (m.rotation x)
    rw [Fintype.sum_prod_type] at h1
    change |rotationError (m.rotation x) - ∑ i, projection m.rotation i x| ≤ _ at h1
    have h2 := abs_sub_abs_le_abs_sub (rotationError (m.rotation x)) (∑ i, projection m.rotation i x)
    have hb := hr.2
    unfold outputBudget at hb
    push_cast at hb
    unfold NoiseModel.outputError
    linarith only [hb,h1,h2,hg,abs_add_le (m.br.partialSum (brTerms p) x) (rotationError (m.rotation x))]
  obtain ⟨i,hi⟩ := l.index hp x
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp hm
  have hj' := congrArg (fun z : ℤ => (z:ℝ)) hj
  push_cast at hj'
  have hv : SamePhase ((Gate.nand.center a b:ℝ)/2^32 + (m.addressError x + (e:ℝ)/2^32))
      (((m.addr x).index:ℝ)/2048) := by
    refine ⟨i+j,?_⟩
    push_cast
    linarith only [hi,hj']
  obtain ⟨k,hk⟩ := (l.br x).finish (valid_precisions hp).2
  let bit := Gate.nand.truth a b
  change encode (readBit positive (m.addr x).index) + m.outputError x =
    ((l.word x).val : ℝ) / 2^32 + k at hk
  rw [(Gate.nand.window a b).select hv ha, show encode bit = (encodeWord bit:ℝ)/2^32 by
    cases bit <;> norm_num [encodeWord,encode]] at hk
  refine ⟨(l.word x).val - encodeWord bit + k*2^32, ?_, ?_⟩
  · dsimp [bit]; rw [Int.ModEq]; omega
  · push_cast
    convert ho using 2
    linarith only [hk]

def raw (x : Tape stock) : RowWords :=
  fun k => toWord (precision stock (some k)) (x (some k))

theorem raw_eq (x : Tape stock) (hx : x none = 0) : keyErrors (raw x) = words x := by
  funext i
  cases i with
  | none => simp [keyErrors,words,hx,sampleWord,integerPart]
  | some k => exact word_value _ _

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (W : SwitchMasks)
    (hk : FitsKey joint s)

def program (h : FitsKey joint s) (ct : Cipher) :=
  (loaded (withRing s R) ct W).run (backend t _) (Native.phase s ct)
    positive (Native.fixedInput admissible) admissible
    (FitsKey.bounded (l := joint) ⟨h.low,h.high⟩ t)

theorem output_eq (x : Tape stock) (hx : x none = 0) (l y : Cipher) (h : FitsKey joint s) :
    readPhase s (nand (withRing s R) W t (raw x) l y) =
    ((program s t R W h (combine .nand l y)).toLookup admissible).word x := by
  rw [nand_eq,raw_eq x hx, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq,read_extract]
  rfl

theorem score_eq (x : Tape stock) (hx : x none = 0) (ct : Cipher) (h : FitsKey joint s) :
    score (trial (withRing s R) t (raw x) ct W) R =
      ∑ i, projection (program s t R W h ct).noise.rotation i x := by
  unfold score trial
  rw [raw_eq x hx]
  rfl

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
