module
public import FormalProof4FHE.TFHE.PBSBatch
@[expose] public section

/-!
# General-parameter certified DAG noise estimator (`Tail.Words.Native.DAG`)

Supports arbitrary `p : Params`, arbitrary target failure exponents `bits_k` per PBS call,
arbitrary two-input TFHEpp gates (`Gate`), free homomorphic negation (`notGate`, 0 PBS),
PBS refresh (`refresh`, 1 PBS), and native 2-PBS TFHEpp `HomMUX` (`andGate` + `andNY` +
free `+1/8` post-addition, output wire noise weight `2`).

1. Exact modular phase and noise-radius lemmas for free negation (`negCipher_margin`),
   heterogeneous weighted 2-input gates (`gate_margin_weighted`), and native `HomMUX`
   post-addition (`muxAdd_margin`).
2. Static wire-weight & PBS-event analyzer (`wireWeight`, `pbsWeights`, `pbsCount`,
   `maxWireWeight`, `maxIncomingWeight`) plus computable per-PBS failure-budget estimator
   (`maxBitsFor`, `estimateStepBits`, `totalFailureBound`).
3. End-to-end certified DAG failure bounds:
   - `certified_het`: heterogeneous per-PBS bound `≤ ∑ k, 1 / 2^(stepBits[k])` under fresh
     per-PBS key-error tapes (any `p : Params`, arbitrary size and depth),
   - `certified_uniform`: uniform-exponent bound `≤ pbsCount ops / 2^bits`,
   - `certified_shared`: arbitrary shared-key measure reduction
     `μ_shared(fail) ≤ (∑ k, 1 / 2^(stepBits[k])) + |μ_shared(fail) - μ_fresh(fail)|`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native.DAG

noncomputable section

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

/-! ## 1. Heterogeneous-budget sequence bound -/

section HetSequence
variable {n : ℕ} {W : Type*} [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
  [Nonempty W] (ν : Measure W) [IsProbabilityMeasure ν]

theorem batch_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bad : Fin n → Ω → Prop) (budget : Fin n → ℝ)
    (h : ∀ i, μ.real {ω | bad i ω} ≤ budget i) :
    μ.real {ω | ∃ i, bad i ω} ≤ ∑ i : Fin n, budget i := by
  let s (i : Fin n) := {ω | bad i ω}
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le Finset.univ s).trans (Finset.sum_le_sum fun i _ => h i))
  rintro ω ⟨i, hi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩

theorem step_average_real (i : Fin n) (bad : (Fin n → W) → Prop) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ν.real {w | bad (Function.update x i w)} ≤ r) :
    (Measure.pi (fun _ : Fin n => ν)).real {x | bad x} ≤ r := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => W) i
    have hp := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => ν) i)
    have hb : MeasurableSet {x | bad x} := (Set.to_countable _).measurableSet
    rw [← hp.measureReal_preimage hb.nullMeasurableSet, measureReal_def,
      Measure.prod_apply_symm (hp.measurable hb)]
    apply ENNReal.toReal_le_of_le_ofReal hr
    refine le_trans (b := ∫⁻ _ : Fin m → W, ENNReal.ofReal r ∂Measure.pi (fun _ => ν))
      ?_ (by simp)
    apply lintegral_mono
    intro y
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have he (w : W) : e.symm (w, y) = Function.update (e.symm (w₀, y)) i w := by
      apply e.injective
      rw [e.apply_symm_apply]
      have hy := e.apply_symm_apply (w₀, y)
      apply Prod.ext
      · change w = Function.update (e.symm (w₀, y)) i w i
        rw [Function.update_self]
      · funext j
        change y j = Function.update (e.symm (w₀, y)) i w (i.succAbove j)
        rw [Function.update_of_ne (Fin.succAbove_ne i j)]
        exact (congrFun (congrArg Prod.snd hy) j).symm
    dsimp only
    rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) hr]
    change ν.real {w | bad (e.symm (w, y))} ≤ _
    have he' : {w | bad (e.symm (w, y))} =
        {w | bad (Function.update (e.symm (w₀, y)) i w)} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      rw [he w]
    rw [he']
    exact h _

omit [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W] [Nonempty W] in
private theorem runSteps_update_het {S : Type*} (init : S) (step : Fin n → S → W → S)
    (x : Fin n → W) (i : Fin n) (w : W) (j : ℕ) (h : j ≤ i.val) :
    runSteps init step (Function.update x i w) j = runSteps init step x j := by
  unfold runSteps
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : j < n := by omega
    have hn : (⟨j, hj⟩ : Fin n) ≠ i := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he)
    rw [states, states, dite_eq_left hj, dite_eq_left hj, ih (by omega), Function.update_of_ne hn]

/-- Heterogeneous-budget sequence bound with step-indexed invariant `good : ℕ → S → Prop`:
step `i` may have its own failure budget `budget i` and transition from `good i.val` to
`good (i.val + 1)`. -/
theorem sequence_bound_het {S : Type*} (init : S) (step : Fin n → S → W → S)
    (good : ℕ → S → Prop) (budget : Fin n → ℝ) (hnn : ∀ i, 0 ≤ budget i)
    (start : good 0 init)
    (bound : ∀ i s, good i.val s → ν.real {w | ¬ good (i.val + 1) (step i s w)} ≤ budget i) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {x | ∃ j ≤ n, ¬ good j (runSteps init step x j)} ≤ ∑ i : Fin n, budget i := by
  let bad (i : Fin n) (x : Fin n → W) :=
    good i.val (runSteps init step x i.val) ∧ ¬ good (i.val + 1) (runSteps init step x (i.val + 1))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (batch_real bad budget ?_)
  · rintro x ⟨j, hj, hfail⟩
    by_contra h
    have hold : ∀ k ≤ n, good k (runSteps init step x k) := by
      intro k hk
      induction k with
      | zero => exact start
      | succ k ih =>
        by_contra hbad
        exact h ⟨⟨k, hk⟩, ih (by omega), hbad⟩
    exact hfail (hold j hj)
  intro i
  apply step_average_real ν i _ (hnn i)
  intro x
  let s := runSteps init step x i.val
  have hstep (w : W) : bad i (Function.update x i w) ↔
      good i.val s ∧ ¬ good (i.val + 1) (step i s w) := by
    have he (y : Fin n → W) : runSteps init step y (i.val + 1) =
        step i (runSteps init step y i.val) (y i) := by
      rw [runSteps, states, dite_eq_left i.isLt]
    unfold bad
    rw [he, runSteps_update_het init step x i w i.val le_rfl, Function.update_self]
  by_cases hs : good i.val s
  · refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (bound i s hs)
    exact fun w hw => ((hstep w).mp hw).2
  · simp only [hstep, hs, false_and, Set.ofPred_false, measureReal_empty]
    exact hnn i

end HetSequence

/-! ## 2. Exact phase & noise-margin lemmas for free NOT, weighted 2-input gates, and HomMUX -/

section CipherAlgebra
variable {p : Params}

/-- Free homomorphic negation on a level-1 TLWE ciphertext (0 PBS). -/
def negCipher (x : Cipher) : Cipher := fun i => -x i

theorem negCipher_eq (x : Cipher) (i : Option Index) :
    ((negCipher x i).toNat : ℤ) ≡ -(x i).toNat [ZMOD 2 ^ 32] := by
  have h : negCipher x i = BitVec.ofInt 32 (-(x i).toNat) := by
    rw [BitVec.ofInt_neg, toInt_word]; rfl
  rw [h, unsigned]
  exact Int.emod_emod _ _

theorem phase_negCipher (s : Setup p) (x : Cipher) :
    phase s (negCipher x) ≡ -phase s x [ZMOD 2 ^ 32] := by
  have hc : (∑ i, s.highKey i * ((negCipher x (some i)).toNat : ℤ)) ≡
      -(∑ i, s.highKey i * ((x (some i)).toNat : ℤ)) [ZMOD 2 ^ 32] := by
    rw [← Finset.sum_neg_distrib]
    apply sum_modEq
    intro i
    exact ((negCipher_eq x (some i)).mul_left _).trans (by ring_nf; exact Int.ModEq.refl _)
  unfold phase
  refine ((negCipher_eq x none).sub hc).trans ?_
  ring_nf
  exact Int.ModEq.refl _

theorem negCipher_margin {a : Bool} {x : Cipher} {s : Setup p} {r : ℝ}
    (hx : Within (phase s x) (encodeWord a) r) :
    Within (phase s (negCipher x)) (encodeWord (!a)) r := by
  obtain ⟨e, he, hr⟩ := hx
  refine ⟨-e, ?_, ?_⟩
  · have hneg : encodeWord (!a) = -encodeWord a := by cases a <;> decide
    rw [hneg]
    refine (phase_negCipher s x).trans ?_
    have h1 := he.neg
    ring_nf at h1 ⊢
    exact h1
  · simpa [neg_div, abs_neg] using hr

/-- TFHEpp `HomMUX` post-addition: adds `andGate(c, t)` and `andNY(c, f)` plus the `+1/8`
(`2^29`) body offset with 0 extra PBS. -/
def muxAdd (x y : Cipher) : Cipher := fun i =>
  x i + y i + match i with
    | none => BitVec.ofInt 32 (2 ^ 29)
    | some _ => 0#32

theorem muxAdd_eq (x y : Cipher) (i : Option Index) :
    ((muxAdd x y i).toNat : ℤ) ≡
      (x i).toNat + (y i).toNat + (if i.isNone then 2 ^ 29 else 0) [ZMOD 2 ^ 32] := by
  have h : muxAdd x y i = BitVec.ofInt 32
      ((x i).toNat + (y i).toNat + (if i.isNone then 2 ^ 29 else 0)) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_add, toInt_word, toInt_word]
    cases i <;> rfl
  rw [h, unsigned]
  exact Int.emod_emod _ _

theorem phase_muxAdd (s : Setup p) (x y : Cipher) :
    phase s (muxAdd x y) ≡ phase s x + phase s y + 2 ^ 29 [ZMOD 2 ^ 32] := by
  have hc : (∑ i, s.highKey i * ((muxAdd x y (some i)).toNat : ℤ)) ≡
      (∑ i, s.highKey i * ((x (some i)).toNat : ℤ)) +
      (∑ i, s.highKey i * ((y (some i)).toNat : ℤ)) [ZMOD 2 ^ 32] := by
    rw [← Finset.sum_add_distrib]
    apply sum_modEq
    intro i
    have hi := muxAdd_eq x y (some i)
    simp only [Option.isNone, Bool.false_eq_true, ite_false, add_zero] at hi
    exact (hi.mul_left _).trans (by ring_nf; exact Int.ModEq.refl _)
  unfold phase
  refine ((muxAdd_eq x y none).sub hc).trans ?_
  simp only [Option.isNone, ite_true]
  ring_nf
  exact Int.ModEq.refl _

theorem muxAdd_center (c t f : Bool) :
    encodeWord (c && t) + encodeWord (!c && f) + 2 ^ 29 = encodeWord (if c then t else f) := by
  cases c <;> cases t <;> cases f <;> rfl

theorem muxAdd_margin {c t f : Bool} {x y : Cipher} {s : Setup p} {rx ry : ℝ}
    (hx : Within (phase s x) (encodeWord (c && t)) rx)
    (hy : Within (phase s y) (encodeWord (!c && f)) ry) :
    Within (phase s (muxAdd x y)) (encodeWord (if c then t else f)) (rx + ry) := by
  obtain ⟨ex, hex, hrx⟩ := hx
  obtain ⟨ey, hey, hry⟩ := hy
  refine ⟨ex + ey, ?_, ?_⟩
  · refine (phase_muxAdd s x y).trans ?_
    have hsum := (hex.add hey).add_right (2 ^ 29)
    refine hsum.trans ?_
    have hc := muxAdd_center c t f
    rw [← hc]
    ring_nf
    exact Int.ModEq.refl _
  · push_cast
    rw [add_div]
    exact lt_of_le_of_lt (abs_add_le _ _) (add_lt_add hrx hry)

/-- Heterogeneous weighted margin lemma for any two-input TFHEpp gate `g`:
if wire `x` has radius `w1/d` and wire `y` has radius `w2/d`, their affine gate combination
has radius `(|g.left|*w1 + |g.right|*w2)/d`. -/
theorem gate_margin_weighted {a b : Bool} {x y : Cipher} {s : Setup p} {w1 w2 d : ℕ}
    (g : Gate) (hx : Within (phase s x) (encodeWord a) ((w1 : ℝ) / d))
    (hy : Within (phase s y) (encodeWord b) ((w2 : ℝ) / d)) :
    Within (phase s (combine g x y)) (g.center a b)
      (((g.form.left.natAbs * w1 + g.form.right.natAbs * w2 : ℕ) : ℝ) / d) := by
  obtain ⟨i, hi, ei⟩ := hx
  obtain ⟨j, hj, ej⟩ := hy
  refine ⟨g.form.left * i + g.form.right * j, ?_, ?_⟩
  · refine (phase_combined s g x y).trans (Int.ModEq.trans
      (((hi.mul_left g.form.left).add (hj.mul_left g.form.right)).add_right _) ?_)
    unfold Gate.center
    ring_nf
    exact Int.ModEq.refl _
  · push_cast
    rw [add_div, mul_div_assoc, mul_div_assoc]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have hl : 0 < |(g.form.left : ℝ)| := by cases g <;> norm_num [Gate.form]
    have hr : 0 < |(g.form.right : ℝ)| := by cases g <;> norm_num [Gate.form]
    have hcl : |(g.form.left : ℝ)| = (g.form.left.natAbs : ℝ) := by
      cases g <;> norm_num [Gate.form]
    have hcr : |(g.form.right : ℝ)| = (g.form.right.natAbs : ℝ) := by
      cases g <;> norm_num [Gate.form]
    have he := add_lt_add (mul_lt_mul_of_pos_left ei hl) (mul_lt_mul_of_pos_left ej hr)
    rw [hcl, hcr] at he ⊢
    exact he.trans_eq (by ring)

theorem within_decode {s : Setup p} {ct : Cipher} {b : Bool} {w d : ℕ}
    (hw : Within (phase s ct) (encodeWord b) ((w : ℝ) / d))
    (hd : w * 8 < d) :
    decodeWord (reduce (phase s ct)) = b := by
  have h1 : (w : ℝ) / d < 1 / 8 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 8)]
    have hcast : ((w * 8 : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hd
    push_cast at hcast
    linarith only [hcast]
  obtain ⟨e, he, hr⟩ := hw
  have hlt : |(e : ℝ) / 2 ^ 32| < 1 / 8 := hr.trans h1
  have he' : ((reduce (phase s ct)).val : ℤ) ≡ encodeWord b + e [ZMOD 2 ^ 32] :=
    (reduce_mod _).symm.trans he
  have hbound : |e| < 2 ^ 29 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32),
      div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ 32)] at hlt
    have : |(e : ℝ)| < (2 ^ 29 : ℝ) := by linarith only [hlt]
    exact_mod_cast this
  set k : ℕ := (reduce (phase s ct)).val with hk
  have hred : 0 ≤ (k : ℤ) ∧ (k : ℤ) < 2 ^ 32 :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast (reduce (phase s ct)).isLt⟩
  rw [Int.ModEq, Int.emod_eq_of_lt hred.1 hred.2] at he'
  unfold decodeWord
  rw [← hk]
  have hlt_e : -(2 ^ 29 : ℤ) < e ∧ e < 2 ^ 29 := abs_lt.mp hbound
  cases b
  · have hcf : encodeWord false = -(2 ^ 29 : ℤ) := rfl
    rw [hcf] at he'
    simp only [decide_eq_false_iff_not]
    omega
  · have hct : encodeWord true = (2 ^ 29 : ℤ) := rfl
    rw [hct] at he'
    simp only [decide_eq_true_eq]
    omega

end CipherAlgebra

/-! ## 3. Native 2-input gate + HomMUX + free NOT DAG IR and static noise analyzer -/

/-- Native TFHEpp DAG operations:
- `refresh i`: 1 PBS (weight `w(i) → 1`)
- `notGate i`: 0 PBS, free homomorphic negation (weight `w(i) → w(i)`)
- `gate g i j`: 1 PBS (weight `|g.left|*w(i) + |g.right|*w(j) → 1`)
- `mux c t f`: 2 PBS (`andGate c t` + `andNY c f`) + free `muxAdd` (output weight `2`). -/
inductive DagOp where
  | refresh (i : ℕ)
  | notGate (i : ℕ)
  | gate (g : Gate) (i j : ℕ)
  | mux (c t f : ℕ)
  deriving Repr

/-- Number of PBS calls performed by a single `DagOp`. -/
def DagOp.pbsCount : DagOp → ℕ
  | .refresh _ => 1
  | .notGate _ => 0
  | .gate _ _ _ => 1
  | .mux _ _ _ => 2

/-- Output wire noise weight of a `DagOp` given prior wire weights. -/
def DagOp.outWeight (w : ℕ → ℕ) : DagOp → ℕ
  | .refresh _ => 1
  | .notGate i => w i
  | .gate _ _ _ => 1
  | .mux _ _ _ => 2

/-- Ordered list of incoming PBS noise weights produced by a single `DagOp`. -/
def DagOp.inWeights (w : ℕ → ℕ) : DagOp → List ℕ
  | .refresh i => [w i]
  | .notGate _ => []
  | .gate g i j => [g.form.left.natAbs * w i + g.form.right.natAbs * w j]
  | .mux c t f => [w c + w t, w c + w f]

/-- Direct plaintext semantics of a `DagOp`. -/
def DagOp.eval (b : ℕ → Bool) : DagOp → Bool
  | .refresh i => b i
  | .notGate i => !(b i)
  | .gate g i j => g.truth (b i) (b j)
  | .mux c t f => if b c then b t else b f

/-- Acyclicity check for a single `DagOp` when `limit` wires exist. -/
def DagOp.legal (limit : ℕ) : DagOp → Bool
  | .refresh i => decide (i < limit)
  | .notGate i => decide (i < limit)
  | .gate _ i j => decide (i < limit ∧ j < limit)
  | .mux c t f => decide (c < limit ∧ t < limit ∧ f < limit)

/-- Forward-ordered DAG validity (`ops[0]` reads `< N`, `ops[k]` reads `< N + k`). -/
def validDag (N : ℕ) : List DagOp → Bool
  | [] => true
  | op :: ops => op.legal N && validDag (N + 1) ops

/-- Static analysis state of a forward-ordered DAG:
- `weights`: list of length `N + ops.length` holding the exact noise weight of each wire,
- `pbsIn`: ordered list of incoming weights for every PBS call in execution order. -/
structure DagProfile where
  weights : List ℕ
  pbsIn : List ℕ
  deriving Repr

/-- Compute the static wire-weight and PBS-incoming-weight profile in O(|V|). -/
def analyze (N initW : ℕ) (ops : List DagOp) : DagProfile :=
  ops.foldl (fun prof op =>
    let w (i : ℕ) := prof.weights.getD i 0
    ⟨prof.weights ++ [op.outWeight w], prof.pbsIn ++ op.inWeights w⟩)
    ⟨List.replicate N initW, []⟩

/-- Total number of PBS calls in a forward-ordered `List DagOp`. -/
def totalPBS (ops : List DagOp) : ℕ :=
  (ops.map DagOp.pbsCount).sum

/-- Maximum wire noise weight across the entire DAG. -/
def maxWireWeight (N initW : ℕ) (ops : List DagOp) : ℕ :=
  (analyze N initW ops).weights.foldl max 0

/-- Maximum incoming PBS noise weight across the entire DAG. -/
def maxIncomingWeight (N initW : ℕ) (ops : List DagOp) : ℕ :=
  (analyze N initW ops).pbsIn.foldl max 0

/-- Find the largest `bits ≤ cap` (`bits ≥ 1`) for which `(Search.Goal.renew w d).check p bits u`
succeeds. Used to auto-estimate the tightest certified per-PBS failure exponent. -/
def maxBitsFor (p : Params) (u d w cap : ℕ) : Option ℕ :=
  let rec loop : ℕ → Option ℕ
    | 0 => none
    | b + 1 =>
      if (Search.Goal.renew w d).check p (b + 1) u then some (b + 1)
      else loop b
  loop cap

/-- Auto-estimate the tightest certified per-PBS `bits_k ≤ cap` for every PBS call in `ops`. -/
def estimateStepBits (p : Params) (u d N initW cap : ℕ) (ops : List DagOp) : Option (List ℕ) :=
  (analyze N initW ops).pbsIn.mapM fun w => maxBitsFor p u d w cap

/-- Exact rational upper bound `∑ k, 1 / 2^(stepBits[k])` on total DAG failure probability. -/
def totalFailureRat (stepBits : List ℕ) : Rat :=
  stepBits.foldl (fun acc b => acc + 1 / (2 : Rat) ^ b) 0

/-- Real-valued heterogeneous failure budget `∑ k, 1 / 2^(stepBits[k])`. -/
def totalFailureReal (stepBits : List ℕ) : ℝ :=
  (stepBits.map fun b => (1 : ℝ) / 2 ^ b).sum

theorem totalFailureRat_cast (stepBits : List ℕ) :
    (totalFailureRat stepBits : ℝ) = totalFailureReal stepBits := by
  have hfold : ∀ (xs : List ℕ) (init : Rat),
      ((xs.foldl (fun acc b => acc + 1 / (2 : Rat) ^ b) init : Rat) : ℝ) =
        (init : ℝ) + (xs.map fun b => (1 : ℝ) / 2 ^ b).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  simpa [totalFailureRat, totalFailureReal] using hfold stepBits 0

/-! ## 4. Atomic register-machine lowering and certified general-`Params` DAG bounds -/

/-- Per-register noise-weight vector `Fin m → ℕ`. -/
abbrev WeightVec (m : ℕ) := Fin m → ℕ

/-- Heterogeneous validity invariant: every wire `j` holds its specification bit within
strict noise radius `W j / d`. -/
def ValidWeighted {p : Params} {m : ℕ} (s : Setup p) (d : ℕ) (W : WeightVec m)
    (r : Registers m) : Prop :=
  ∀ j, Within (phase s (r j).2) (encodeWord (r j).1) ((W j : ℝ) / d)

theorem ValidWeighted.decode {p : Params} {m : ℕ} {s : Setup p} {d : ℕ} {W : WeightVec m}
    {r : Registers m} (hr : ValidWeighted s d W r) (j : Fin m) (hd : W j * 8 < d) :
    decodeWord (reduce (phase s (r j).2)) = (r j).1 :=
  within_decode (hr j) hd

/-- Incoming PBS noise weight of an `Operation` under register weights `W`. -/
def opWeight {m : ℕ} (W : WeightVec m) : Operation m → ℕ
  | .refresh i => W i
  | .binary g i j => g.form.left.natAbs * W i + g.form.right.natAbs * W j

theorem opInputWeighted {p : Params} {m d w : ℕ} {s : Setup p} {W : WeightVec m}
    {r : Registers m} (op : Operation m) (hr : ValidWeighted s d W r)
    (hw : opWeight W op ≤ w) :
    Within (phase s (op.operand r)) (op.center r) ((w : ℝ) / d) := by
  have hc : Within (phase s (op.operand r)) (op.center r) ((opWeight W op : ℝ) / d) := by
    cases op with
    | refresh i => exact hr i
    | binary g i j => exact gate_margin_weighted g (hr i) (hr j)
  obtain ⟨e, he, hlt⟩ := hc
  exact ⟨e, he, hlt.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hw) (by positivity))⟩

/-- A general-`Params` heterogeneous-weight DAG instruction (either 0-PBS `notGate`,
1-PBS `refresh`/`gate`, or 2-PBS native `HomMUX`) over `m` registers. -/
inductive WiredStep (m : ℕ) where
  | freeNot (dest src : Fin m)
  | pbsOp (dest : Fin m) (op : Operation m) (bits : ℕ)
  | nativeMux (tmp1 tmp2 dest c t f : Fin m) (bits1 bits2 : ℕ)

/-- Update the static weight vector after a `WiredStep`. -/
def WiredStep.nextWeight {m : ℕ} (W : WeightVec m) : WiredStep m → WeightVec m
  | .freeNot dest src => Function.update W dest (W src)
  | .pbsOp dest _ _ => Function.update W dest 1
  | .nativeMux tmp1 tmp2 dest _ _ _ _ _ =>
    Function.update (Function.update (Function.update W tmp1 1) tmp2 1) dest 2

/-- List of `(incomingWeight, bits)` pairs checked for a `WiredStep`. -/
def WiredStep.checks {m : ℕ} (W : WeightVec m) : WiredStep m → List (ℕ × ℕ)
  | .freeNot _ _ => []
  | .pbsOp _ (.refresh i) b => [(W i, b)]
  | .pbsOp _ (.binary g i j) b => [(g.form.left.natAbs * W i + g.form.right.natAbs * W j, b)]
  | .nativeMux _ _ _ c t f b1 b2 => [(W c + W t, b1), (W c + W f, b2)]

/-- Failure budget contributed by a single `WiredStep`. -/
def WiredStep.budget {m : ℕ} : WiredStep m → ℝ
  | .freeNot _ _ => 0
  | .pbsOp _ _ b => 1 / 2 ^ b
  | .nativeMux _ _ _ _ _ _ b1 b2 => 1 / 2 ^ b1 + 1 / 2 ^ b2

theorem WiredStep.budget_nonneg {m : ℕ} (st : WiredStep m) : 0 ≤ st.budget := by
  cases st <;> simp only [budget] <;> positivity

/-- Single-step PBS runner using `WordTape p × WordTape p` (so 0-PBS uses none,
1-PBS uses `.1`, and 2-PBS native `HomMUX` uses `.1` then `.2`). -/
def WiredStep.run {p : Params} {m : ℕ} (lib : Library p) (s : Setup p) (hp : valid p = true)
    (st : WiredStep m) (r : Registers m) (xy : WordTape p × WordTape p) : Registers m :=
  match st with
  | .freeNot dest src =>
    Function.update r dest (!(r src).1, negCipher (r src).2)
  | .pbsOp dest op _ =>
    Function.update r dest
      (op.expected r, process lib s hp (op.operand r) (values xy.1) positive)
  | .nativeMux tmp1 tmp2 dest c t f _ _ =>
    let op1 : Operation m := .binary .andGate c t
    let op2 : Operation m := .binary .andNY c f
    let ct1 := process lib s hp (op1.operand r) (values xy.1) positive
    let r1 := Function.update r tmp1 (op1.expected r, ct1)
    let ct2 := process lib s hp (op2.operand r) (values xy.2) positive
    let r2 := Function.update r1 tmp2 (op2.expected r, ct2)
    Function.update r2 dest
      (if (r c).1 then (r t).1 else (r f).1, muxAdd ct1 ct2)

/-- Product of two fresh independent key-word tapes (supporting 0-, 1-, and 2-PBS steps). -/
abbrev pairKeyWords {p : Params} (rows : RowLaws p) : Measure (WordTape p × WordTape p) :=
  (keyWords rows).prod (keyWords rows)

instance pairKeyWords_prob {p : Params} (rows : RowLaws p) :
    IsProbabilityMeasure (pairKeyWords rows) := by
  unfold pairKeyWords; infer_instance

private theorem pbs_step_bound {p : Params} {m u d bits : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}
    (lib : Library p) (s : Setup p) (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (rows : RowLaws p) (h : Accurate lib ε conv)
    (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (W : WeightVec m) (r : Registers m) (hr : ValidWeighted s d W r)
    (op : Operation m)
    (ok : (Search.Goal.renew (opWeight W op) d).check p bits u = true) :
    (keyWords rows).real {x | ¬ Within
      (phase s (process lib s hp (op.operand r) (values x) positive))
      (encodeWord (op.expected r)) (1 / (d : ℝ))} ≤ 1 / 2 ^ bits := by
  have hh := restores lib s hp ok hl hn rows h hc hu (op.window r) _ (opInputWeighted op hr le_rfl)
  have hm : MeasurableSet {x : WordTape p | ¬ Within
      (phase s (process lib s hp (op.operand r) (values x) positive))
      (encodeWord (op.expected r)) (1 / (d : ℝ))} :=
    (Set.to_countable _).measurableSet
  rw [keyWords, measureReal_def, Measure.map_apply (toWords_measurable p) hm]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hh
  intro t ht
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, values_eq] using ht

/-- Single-step certified transition theorem for ANY `WiredStep` (free NOT, 1-PBS gate/refresh,
or 2-PBS native `HomMUX`) under arbitrary `p : Params`. -/
theorem WiredStep.step_bound {p : Params} {m u d : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}
    (lib : Library p) (s : Setup p) (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (rows : RowLaws p) (h : Accurate lib ε conv)
    (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (W : WeightVec m) (st : WiredStep m)
    (hok : ∀ pair ∈ st.checks W, (Search.Goal.renew pair.1 d).check p pair.2 u = true)
    (r : Registers m) (hr : ValidWeighted s d W r) :
    (pairKeyWords rows).real
      {xy | ¬ ValidWeighted s d (st.nextWeight W) (st.run lib s hp r xy)} ≤ st.budget := by
  cases st with
  | freeNot dest src =>
    have hdet : ∀ xy : WordTape p × WordTape p,
        ValidWeighted s d (WiredStep.nextWeight W (.freeNot dest src))
          (WiredStep.run lib s hp (.freeNot dest src) r xy) := by
      intro xy j
      simp only [WiredStep.nextWeight, WiredStep.run]
      by_cases hj : j = dest
      · subst hj
        simp only [Function.update_self]
        exact negCipher_margin (hr src)
      · simp only [Function.update_of_ne hj]
        exact hr j
    have hemp : {xy : WordTape p × WordTape p |
        ¬ ValidWeighted s d (WiredStep.nextWeight W (.freeNot dest src))
          (WiredStep.run lib s hp (.freeNot dest src) r xy)} = ∅ := by
      ext xy; simp [hdet xy]
    rw [hemp, measureReal_empty]; rfl
  | pbsOp dest op b =>
    have hok' : (Search.Goal.renew (opWeight W op) d).check p b u = true := by
      cases op with
      | refresh i => exact hok (W i, b) (by simp [WiredStep.checks])
      | binary g i j =>
        exact hok (g.form.left.natAbs * W i + g.form.right.natAbs * W j, b)
          (by simp [WiredStep.checks])
    have h1 := pbs_step_bound lib s hp hl hn rows h hc hu W r hr op hok'
    have hsub : {xy : WordTape p × WordTape p |
        ¬ ValidWeighted s d (WiredStep.nextWeight W (.pbsOp dest op b))
          (WiredStep.run lib s hp (.pbsOp dest op b) r xy)} ⊆
        Prod.fst ⁻¹' {x : WordTape p | ¬ Within
          (phase s (process lib s hp (op.operand r) (values x) positive))
          (encodeWord (op.expected r)) (1 / (d : ℝ))} := by
      intro xy hbad hgood
      apply hbad
      intro j
      simp only [WiredStep.nextWeight, WiredStep.run]
      by_cases hj : j = dest
      · subst hj
        simpa only [Function.update_self, Nat.cast_one] using hgood
      · simp only [Function.update_of_ne hj]
        exact hr j
    refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
    have hm : MeasurableSet {x : WordTape p | ¬ Within
        (phase s (process lib s hp (op.operand r) (values x) positive))
        (encodeWord (op.expected r)) (1 / (d : ℝ))} := (Set.to_countable _).measurableSet
    rw [pairKeyWords, measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet]
    exact h1
  | nativeMux tmp1 tmp2 dest c t f b1 b2 =>
    have hok1 : (Search.Goal.renew (W c + W t) d).check p b1 u = true := by
      exact hok (W c + W t, b1) (by simp [WiredStep.checks])
    have hok2 : (Search.Goal.renew (W c + W f) d).check p b2 u = true := by
      exact hok (W c + W f, b2) (by simp [WiredStep.checks])
    let op1 : Operation m := .binary .andGate c t
    let op2 : Operation m := .binary .andNY c f
    have h1 : (keyWords rows).real {x | ¬ Within
        (phase s (process lib s hp (op1.operand r) (values x) positive))
        (encodeWord (op1.expected r)) (1 / (d : ℝ))} ≤ 1 / 2 ^ b1 := by
      apply pbs_step_bound lib s hp hl hn rows h hc hu W r hr op1
      simpa [op1, opWeight, Gate.form] using hok1
    have h2 : (keyWords rows).real {y | ¬ Within
        (phase s (process lib s hp (op2.operand r) (values y) positive))
        (encodeWord (op2.expected r)) (1 / (d : ℝ))} ≤ 1 / 2 ^ b2 := by
      apply pbs_step_bound lib s hp hl hn rows h hc hu W r hr op2
      simpa [op2, opWeight, Gate.form] using hok2
    let A : Set (WordTape p × WordTape p) := Prod.fst ⁻¹' {x | ¬ Within
      (phase s (process lib s hp (op1.operand r) (values x) positive))
      (encodeWord (op1.expected r)) (1 / (d : ℝ))}
    let B : Set (WordTape p × WordTape p) := Prod.snd ⁻¹' {y | ¬ Within
      (phase s (process lib s hp (op2.operand r) (values y) positive))
      (encodeWord (op2.expected r)) (1 / (d : ℝ))}
    have hsub : {xy : WordTape p × WordTape p |
        ¬ ValidWeighted s d (WiredStep.nextWeight W (.nativeMux tmp1 tmp2 dest c t f b1 b2))
          (WiredStep.run lib s hp (.nativeMux tmp1 tmp2 dest c t f b1 b2) r xy)} ⊆ A ∪ B := by
      intro xy hbad
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hg1 : Within (phase s (process lib s hp (op1.operand r) (values xy.1) positive))
          (encodeWord ((r c).1 && (r t).1)) (1 / (d : ℝ)) := by
        simpa [A, op1, Operation.expected, Gate.truth] using hnot.1
      have hg2 : Within (phase s (process lib s hp (op2.operand r) (values xy.2) positive))
          (encodeWord (!(r c).1 && (r f).1)) (1 / (d : ℝ)) := by
        simpa [B, op2, Operation.expected, Gate.truth] using hnot.2
      apply hbad
      intro j
      simp only [WiredStep.nextWeight, WiredStep.run]
      by_cases hjd : j = dest
      · subst hjd
        simp only [Function.update_self, Nat.cast_ofNat]
        have hsum := muxAdd_margin hg1 hg2
        have h2d : (1 : ℝ) / d + 1 / d = 2 / d := by ring
        simpa only [h2d] using hsum
      · simp only [Function.update_of_ne hjd]
        by_cases hj2 : j = tmp2
        · subst hj2
          simpa only [Function.update_self, Nat.cast_one, op2, Operation.expected, Gate.truth] using hg2
        · simp only [Function.update_of_ne hj2]
          by_cases hj1 : j = tmp1
          · subst hj1
            simpa only [Function.update_self, Nat.cast_one, op1, Operation.expected, Gate.truth] using hg1
          · simp only [Function.update_of_ne hj1]
            exact hr j
    refine le_trans (measureReal_mono hsub (measure_ne_top _ _))
      ((measureReal_union_le A B).trans (add_le_add ?_ ?_))
    · have hm1 : MeasurableSet {x : WordTape p | ¬ Within
          (phase s (process lib s hp (op1.operand r) (values x) positive))
          (encodeWord (op1.expected r)) (1 / (d : ℝ))} := (Set.to_countable _).measurableSet
      rw [pairKeyWords, measurePreserving_fst.measureReal_preimage hm1.nullMeasurableSet]
      exact h1
    · have hm2 : MeasurableSet {y : WordTape p | ¬ Within
          (phase s (process lib s hp (op2.operand r) (values y) positive))
          (encodeWord (op2.expected r)) (1 / (d : ℝ))} := (Set.to_countable _).measurableSet
      rw [pairKeyWords, measurePreserving_snd.measureReal_preimage hm2.nullMeasurableSet]
      exact h2

/-- Weight trajectory after executing the first `j` steps of `code : Fin n → WiredStep m`. -/
def weightAt {m n : ℕ} (W0 : WeightVec m) (code : Fin n → WiredStep m) : ℕ → WeightVec m
  | 0 => W0
  | j + 1 => if h : j < n then (code ⟨j, h⟩).nextWeight (weightAt W0 code j) else weightAt W0 code j

/-- Execute `code : Fin n → WiredStep m` for `j` steps from initial registers `init`. -/
def runProgram {p : Params} {m n : ℕ} (lib : Library p) (s : Setup p) (hp : valid p = true)
    (code : Fin n → WiredStep m) (init : Registers m)
    (x : Fin n → WordTape p × WordTape p) (j : ℕ) : Registers m :=
  runSteps init (fun i r xy => (code i).run lib s hp r xy) x j

/-- Master general-`Params` heterogeneous DAG certification theorem (fresh per-PBS keys):
for ANY `p : Params`, ANY certified backend `lib`, ANY arbitrary-wiring DAG `code` of
2-input gates + free `NOT` + `refresh` + native 2-PBS `HomMUX`, the probability that ANY
wire at ANY step violates its certified noise bound `weightAt W0 code j wire / d` is at most
`∑ i : Fin n, (code i).budget`. -/
theorem certified_het {p : Params} {m n u d : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}
    (lib : Library p) (s : Setup p) (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (rows : RowLaws p) (h : Accurate lib ε conv)
    (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (W0 : WeightVec m) (code : Fin n → WiredStep m)
    (hok : ∀ i : Fin n, ∀ pair ∈ (code i).checks (weightAt W0 code i.val),
      (Search.Goal.renew pair.1 d).check p pair.2 u = true)
    (init : Registers m) (hr : ValidWeighted s d W0 init) :
    (Measure.pi (fun _ : Fin n => pairKeyWords rows)).real
      {x | ∃ j ≤ n, ¬ ValidWeighted s d (weightAt W0 code j)
        (runProgram lib s hp code init x j)} ≤
      ∑ i : Fin n, (code i).budget := by
  refine sequence_bound_het (pairKeyWords rows) init
    (fun i r xy => (code i).run lib s hp r xy)
    (fun j r => ValidWeighted s d (weightAt W0 code j) r)
    (fun i => (code i).budget) (fun i => (code i).budget_nonneg) hr ?_
  intro i r hir
  have hnext : weightAt W0 code (i.val + 1) = (code i).nextWeight (weightAt W0 code i.val) := by
    rw [weightAt, dite_eq_left i.isLt]
  rw [hnext]
  exact WiredStep.step_bound lib s hp hl hn rows h hc hu
    (weightAt W0 code i.val) (code i) (hok i) r hir

/-- Corollary: exact decoding of every final wire when `weightAt W0 code n j * 8 < d`. -/
theorem certified_decode {p : Params} {m n u d : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}
    (lib : Library p) (s : Setup p) (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (rows : RowLaws p) (h : Accurate lib ε conv)
    (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (W0 : WeightVec m) (code : Fin n → WiredStep m)
    (hok : ∀ i : Fin n, ∀ pair ∈ (code i).checks (weightAt W0 code i.val),
      (Search.Goal.renew pair.1 d).check p pair.2 u = true)
    (hdec : ∀ j : Fin m, weightAt W0 code n j * 8 < d)
    (init : Registers m) (hr : ValidWeighted s d W0 init) :
    (Measure.pi (fun _ : Fin n => pairKeyWords rows)).real
      {x | ∃ j : Fin m,
        decodeWord (reduce (phase s (runProgram lib s hp code init x n j).2)) ≠
          (runProgram lib s hp code init x n j).1} ≤
      ∑ i : Fin n, (code i).budget := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (certified_het lib s hp hl hn rows h hc hu W0 code hok init hr)
  rintro x ⟨j, hj⟩
  refine ⟨n, le_rfl, fun hvalid => hj (hvalid.decode j (hdec j))⟩

/-- General-`Params` conditional shared-key DAG reduction:
for ANY shared-key probability measure `μShared` over `Ω` and ANY shared-key DAG failure
event `sharedFail`, the shared-key failure probability is bounded by the certified fresh-key
heterogeneous budget `∑ i, (code i).budget` plus the distinguishing advantage between
`μShared(sharedFail)` and the fresh-key DAG failure probability. -/
theorem certified_shared {p : Params} {m n u d : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}
    {Ω : Type*} [MeasurableSpace Ω] (μShared : Measure Ω) [IsProbabilityMeasure μShared]
    (sharedFail : Set Ω)
    (lib : Library p) (s : Setup p) (hp : valid p = true) (hl : p.lowBits = 16)
    (hn : 0 < switched p) (rows : RowLaws p) (h : Accurate lib ε conv)
    (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (W0 : WeightVec m) (code : Fin n → WiredStep m)
    (hok : ∀ i : Fin n, ∀ pair ∈ (code i).checks (weightAt W0 code i.val),
      (Search.Goal.renew pair.1 d).check p pair.2 u = true)
    (init : Registers m) (hr : ValidWeighted s d W0 init) :
    μShared.real sharedFail ≤
      (∑ i : Fin n, (code i).budget) +
      |μShared.real sharedFail -
        (Measure.pi (fun _ : Fin n => pairKeyWords rows)).real
          {x | ∃ j ≤ n, ¬ ValidWeighted s d (weightAt W0 code j)
            (runProgram lib s hp code init x j)}| := by
  have hfresh := certified_het lib s hp hl hn rows h hc hu W0 code hok init hr
  have habs := le_abs_self (μShared.real sharedFail -
    (Measure.pi (fun _ : Fin n => pairKeyWords rows)).real
      {x | ∃ j ≤ n, ¬ ValidWeighted s d (weightAt W0 code j)
        (runProgram lib s hp code init x j)})
  linarith only [hfresh, habs]

/-! ## 5. Decidable certificate checker for `WiredStep` programs -/

/-- Decidable certificate checker verifying that every PBS call in `code` passes
`(Search.Goal.renew w d).check p bits u = true` along the exact evolving weight trajectory. -/
def checkWired (p : Params) (u d : ℕ) {m n : ℕ} (W0 : WeightVec m)
    (code : Fin n → WiredStep m) : Bool :=
  (List.finRange n).all fun i =>
    ((code i).checks (weightAt W0 code i.val)).all fun pair =>
      (Search.Goal.renew pair.1 d).check p pair.2 u

theorem checkWired_sound {p : Params} {u d m n : ℕ} {W0 : WeightVec m}
    {code : Fin n → WiredStep m} (h : checkWired p u d W0 code = true) :
    ∀ i : Fin n, ∀ pair ∈ (code i).checks (weightAt W0 code i.val),
      (Search.Goal.renew pair.1 d).check p pair.2 u = true := by
  simp only [checkWired, List.all_eq_true] at h
  intro i pair hp
  exact h i (List.mem_finRange i) pair hp

/-- Rational total failure budget of a `WiredStep` program. -/
def wiredBudgetRat {m n : ℕ} (code : Fin n → WiredStep m) : Rat :=
  (List.finRange n).foldl (fun acc i =>
    acc + match code i with
      | .freeNot _ _ => 0
      | .pbsOp _ _ b => 1 / (2 : Rat) ^ b
      | .nativeMux _ _ _ _ _ _ b1 b2 => 1 / (2 : Rat) ^ b1 + 1 / (2 : Rat) ^ b2) 0

theorem wiredBudgetRat_cast {m n : ℕ} (code : Fin n → WiredStep m) :
    (wiredBudgetRat code : ℝ) = ∑ i : Fin n, (code i).budget := by
  let f (i : Fin n) : Rat := match code i with
    | .freeNot _ _ => 0
    | .pbsOp _ _ b => 1 / (2 : Rat) ^ b
    | .nativeMux _ _ _ _ _ _ b1 b2 => 1 / (2 : Rat) ^ b1 + 1 / (2 : Rat) ^ b2
  have hf : ∀ i, (f i : ℝ) = (code i).budget := by
    intro i
    cases hc : code i <;> simp [f, hc, WiredStep.budget]
  have hfold : ∀ (xs : List (Fin n)) (init : Rat),
      ((xs.foldl (fun acc i => acc + f i) init : Rat) : ℝ) =
        (init : ℝ) + (xs.map fun i => (f i : ℝ)).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      push_cast
      ring
  have h1 : (wiredBudgetRat code : ℝ) = ((List.finRange n).map fun i => (f i : ℝ)).sum := by
    simpa [wiredBudgetRat, f] using hfold (List.finRange n) 0
  rw [h1]
  have hmap : ((List.finRange n).map fun i => (f i : ℝ)) =
      ((List.finRange n).map fun i => (code i).budget) := by
    exact List.map_congr_left fun i _ => hf i
  rw [hmap, ← Fin.sum_univ_def]

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native.DAG
