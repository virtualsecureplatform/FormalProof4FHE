module

public import FormalProof4FHE.TFHE.PBSPhase
public import FormalProof4FHE.TFHE.PBSRows

@[expose] public section

/-!
# Local phase equations for a conventional PBS

Follow the coefficient that will reach output index zero. A binary CMUX
either keeps the old index or reads it at a shifted position. The signed
weights on the difference polynomial include the choice bit, decryption
sign and negacyclic wrap. This file reduces the global PhaseTrace
obligations to individual switching and external product updates.
-/

open MeasureTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail

noncomputable section

def SamePhase (x y : ℝ) : Prop := ∃ k : ℤ, x = y + k

theorem SamePhase.trans {x y z : ℝ} (a : SamePhase x y) (b : SamePhase y z) :
    SamePhase x z := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨j+i, by rw [hi, hj, Int.cast_add, add_assoc]⟩

theorem sum_same {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (h : ∀ i, SamePhase (x i) (y i)) : SamePhase (∑ i, x i) (∑ i, y i) := by
  unfold SamePhase at h
  choose k hk using h
  exact ⟨∑ i, k i, by simp_rw [hk]; rw [Finset.sum_add_distrib, Int.cast_sum]⟩

theorem telescope (a : ℕ → ℝ) (n : ℕ) :
    ∑ i : Fin n, (a (i.val+1) - a i.val) = a n - a 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => a (i+1) - a i), Finset.sum_range_sub]

/-- Each update uses a fixed number of row-error summands. Zero summands
cover skipped lookups. The two sums telescope independently. -/
private theorem updates {n width : ℕ} {start finish : ℝ}
    (a noise : ℕ → ℝ) (inc : Fin n → ℝ)
    (first : SamePhase start (a 0)) (last : SamePhase (a n) finish)
    (step : ∀ i : Fin n, SamePhase
      (inc i + (noise ((i.val+1)*width) - noise (i.val*width))) (a (i.val+1) - a i.val)) :
    SamePhase (start + ∑ i, inc i + (noise (n*width) - noise 0)) finish := by
  have ht := sum_same _ _ step
  rw [Finset.sum_add_distrib, telescope a,
    telescope (fun i => noise (i*width)), Nat.zero_mul] at ht
  obtain ⟨x, hx⟩ := first
  obtain ⟨y, hy⟩ := ht
  obtain ⟨z, hz⟩ := last
  refine ⟨x+y+z, ?_⟩
  push_cast
  linarith

/-- Shift the signed digits back to their positions in the high torus. -/
def expandedWord (x : ℤ) (w l : ℕ) : ℤ :=
  let d := 32 - l*w
  let step := (2:ℤ)^d
  let shifted := (x + step * offset w l + halfStep d) % (2^32)
  step * reconstruct w (shifted / step) l

theorem expandedWord_phase (x weight : ℤ) {w l : ℕ} (h : l*w ≤ 32) :
    SamePhase ((weight:ℝ) * expandedWord x w l / 2^32)
      ((weight:ℝ) * rounded x (32-l*w) / 2^32) := by
  have hq : (2:ℤ)^(32-l*w) * ((2:ℤ)^w)^l = 2^32 := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm w l, Nat.sub_add_cancel h]
  have he := decomposition x w l (32-l*w)
  dsimp only at he
  rw [hq] at he
  obtain ⟨k, hk⟩ := he
  change x - expandedWord x w l = _ at hk
  have h' : expandedWord x w l = rounded x (32-l*w) - 2^32*k := by
    rw [rounded_eq]
    linear_combination -hk
  refine ⟨-weight*k, ?_⟩
  rw [h']
  push_cast
  ring

variable {p : Params} {u : ℕ}

/-- Phase of the initial copied ciphertext, before the suffix updates. -/
def SwitchData.copiedPhase (s : SwitchData p) : ℝ :=
  ((rounded s.body (32 - p.lowBits) : ℝ) -
    ∑ i, (s.prefixKey i : ℝ) * rounded (s.prefixMask i) (32 - p.lowBits)) / 2^32

/-- One suffix update subtracts the signed table messages plus the signed
row-error increment. The latter includes the sign of the subtraction. -/
structure SwitchTrace (s : SwitchData p) (a : AddressData p) (noise : ℕ → ℝ) where
  state : ℕ → ℝ
  first : SamePhase s.copiedPhase (state 0)
  step : ∀ i : Fin (switched p), SamePhase
    (-((s.suffixKey i : ℝ) * expandedWord (s.suffix i) p.ksBits p.ksRows / 2^32) +
      (noise ((i.val+1)*p.ksRows) - noise (i.val*p.ksRows)))
    (state (i.val+1) - state i.val)
  last : SamePhase (state (switched p)) a.phase

theorem SwitchTrace.finish {s : SwitchData p} {a : AddressData p} {noise : ℕ → ℝ}
    (t : SwitchTrace s a noise) (h : p.ksRows*p.ksBits ≤ 32) :
    SamePhase (s.represented + (noise (ksTerms p) - noise 0)) a.phase := by
  let part := fun i => -((s.suffixKey i : ℝ) *
    rounded (s.suffix i) (32-p.ksRows*p.ksBits) / 2^32)
  have he : s.represented = s.copiedPhase + ∑ i, part i := by
    simp only [SwitchData.represented, SwitchData.copiedPhase, part,
      Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [he]
  refine updates (width := p.ksRows) t.state noise part t.first t.last ?_
  intro i
  obtain ⟨k, hk⟩ := expandedWord_phase (s.suffix i) (s.suffixKey i) h
  refine SamePhase.trans ?_ (t.step i)
  exact ⟨k, by unfold part; rw [hk]; ring⟩

def AddressData.shift (a : AddressData p) (i : Fin p.n) : ℤ :=
  (if a.key i then (1:ℤ) else 0) * nearest (a.mask i) (p.lowBits - 11)

/-- The required coefficient before step i is the negative sum of remaining
selected rotations. Use signed indices with antiperiodic extension. -/
def AddressData.target (a : AddressData p) (i : ℕ) : ℤ :=
  -∑ j : Fin p.n, if i ≤ j.val then a.shift j else 0

theorem AddressData.last (a : AddressData p) : a.target p.n = 0 := by
  simp [target, show ∀ j : Fin p.n, ¬p.n ≤ j.val from fun j => Nat.not_le_of_gt j.isLt]

theorem AddressData.first (a : AddressData p) :
    a.target 0 + nearest (a.body - a.correction.tdiv 2) (p.lowBits - 11) = a.index := by
  simp [target, index, shift, sub_eq_neg_add]

theorem AddressData.previous (a : AddressData p) (i : Fin p.n) :
    a.target (i.val+1) - a.shift i = a.target i.val := by
  have he (j : Fin p.n) : (if i.val ≤ j.val then a.shift j else 0) =
      (if i.val+1 ≤ j.val then a.shift j else 0) + (if j = i then a.shift j else 0) := by
    split_ifs <;> omega
  unfold target
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Before the gadget decomposition, this projection of the signed
difference is old phase minus selected phase. -/
def RotationData.difference (r : RotationData p u) (i : Fin p.n) : ℝ :=
  ∑ j, (r.weight i j : ℝ) * r.coeff i j / 2^32

def RotationData.expanded (r : RotationData p u) (i : Fin p.n) : ℝ :=
  ∑ j, (r.weight i j : ℝ) * expandedWord (r.coeff i j) p.bgBits p.levels / 2^32

def RotationData.residual (r : RotationData p u) (i : Fin p.n) : ℝ :=
  ∑ j, (r.weight i j : ℝ) * roundingError (r.coeff i j) (32-p.levels*p.bgBits) / 2^32

theorem RotationData.reconstruction (r : RotationData p u) (i : Fin p.n)
    (h : p.levels*p.bgBits ≤ 32) :
    SamePhase (r.expanded i) (r.difference i - r.residual i) := by
  unfold expanded difference residual
  rw [← Finset.sum_sub_distrib]
  apply sum_same
  intro j
  have e := expandedWord_phase (r.coeff i j) (r.weight i j) h
  rwa [rounded_eq, Int.cast_sub, mul_sub, sub_div] at e

/-- One coefficient path, expressed by the input and output phases of
each external product. The old phase is read at the next index, and
the difference supplies the selected shift. -/
structure RotationTrace (a : AddressData p) (r : RotationData p u)
    (noise : ℕ → ℝ) (word : Fin (2^32)) (lut : ℤ → Bool := testVectorBit) where
  phase : ℕ → ℤ → ℝ
  zero : noise 0 = 0
  initial : ∀ j, SamePhase
    (encode (lut (j + nearest (a.body - a.correction.tdiv 2) (p.lowBits - 11))))
    (phase 0 j)
  difference : ∀ i : Fin p.n,
    let j := a.target (i.val+1)
    SamePhase (phase i.val (j - a.shift i)) (phase i.val j - r.difference i)
  product : ∀ i : Fin p.n,
    let j := a.target (i.val+1)
    let width := 2 * p.levels * 1024
    SamePhase (phase i.val j - r.expanded i +
      (noise ((i.val+1)*width) - noise (i.val*width)) + r.backend i / 2^32)
      (phase (i.val+1) j)
  extract : SamePhase (phase p.n 0) ((word.val : ℝ) / 2^32)

theorem RotationTrace.finish {a : AddressData p} {r : RotationData p u}
    {noise : ℕ → ℝ} {word : Fin (2^32)} {lut : ℤ → Bool} (t : RotationTrace a r noise word lut)
    (h : p.levels*p.bgBits ≤ 32) :
    SamePhase (encode (lut a.index) + (noise (brTerms p) + rotationError r))
      ((word.val:ℝ) / 2^32) := by
  let inc := fun i => r.residual i + r.backend i / 2^32
  let state := fun i => t.phase i (a.target i)
  let width := 2 * p.levels * 1024
  have first : SamePhase (encode (lut a.index)) (state 0) := by
    rw [← a.first]
    exact t.initial (a.target 0)
  have last : SamePhase (state p.n) ((word.val : ℝ) / 2^32) := by
    unfold state
    rw [a.last]
    exact t.extract
  have he : rotationError r = ∑ i, inc i := by
    simp only [rotationError, inc, RotationData.residual, Finset.sum_div, add_div]
  have step (i : Fin p.n) : SamePhase
      (inc i + (noise ((i.val+1)*width) - noise (i.val*width)))
      (state (i.val+1) - state i.val) := by
    obtain ⟨x, hx⟩ := t.difference i
    obtain ⟨y, hy⟩ := r.reconstruction i h
    obtain ⟨z, hz⟩ := t.product i
    rw [a.previous i] at hx
    refine ⟨x+y+z, ?_⟩
    unfold inc state width
    push_cast
    linarith
  have ht := updates state noise inc first last step
  rw [t.zero, sub_zero, ← he, add_assoc, add_comm (rotationError r)] at ht
  exact ht

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {m : NoiseModel p u μ} {message : Ω → Bool}

/-- A local execution witness. Switching updates use one group per
suffix mask. Blind rotation updates use one group per low key bit. -/
structure LocalSteps (m : NoiseModel p u μ) (inputPhase : Ω → ℝ) (lut : ℤ → Bool) where
  word : Ω → Fin (2^32)
  input : ∀ ω, SamePhase (inputPhase ω + m.ks.partialSum 0 ω) (m.iks ω).phase
  ks : ∀ ω, SwitchTrace (m.iks ω) (m.addr ω) (fun i => m.ks.partialSum i ω)
  br : ∀ ω, RotationTrace (m.addr ω) (m.rotation ω) (fun i => m.br.partialSum i ω) (word ω) lut

abbrev Execution (m : NoiseModel p u μ) (message : Ω → Bool) :=
  LocalSteps m (fun ω => encode (message ω)) testVectorBit

theorem valid_precisions (h : valid p = true) :
    p.ksRows*p.ksBits ≤ 32 ∧ p.levels*p.bgBits ≤ 32 := by
  unfold valid at h
  obtain ⟨_,_,_,low,_,_,_,ks,_,_,br,_⟩ := of_decide_eq_true h
  exact ⟨ks.trans low, br.le⟩

def Execution.toPhaseTrace (e : Execution m message) (h : valid p = true) :
    PhaseTrace m message where
  word := e.word
  input := e.input
  switched ω := (e.ks ω).finish (valid_precisions h).1
  extracted ω := (e.br ω).finish (valid_precisions h).2

theorem soundExecution {bits : ℕ} (ok : check p bits u = true) (e : Execution m message) :
    μ.real {ω | decodeWord (e.word ω) ≠ message ω} ≤ 1 / 2^bits := by
  have h := ok
  simp only [check, Bool.and_eq_true] at h
  exact soundWords ok (e.toPhaseTrace h.1.1.1)

theorem soundMeanExecution {bits : ℕ} {caps : MeanCaps} (ok : checkMeans p bits u caps = true)
    (l : MeanModel m caps) (e : Execution m message) :
    μ.real {ω | decodeWord (e.word ω) ≠ message ω} ≤ 1 / 2^bits := by
  have h := ok
  simp only [checkMeans, Bool.and_eq_true] at h
  exact soundMeanWords ok l (e.toPhaseTrace h.1.1.1)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail
