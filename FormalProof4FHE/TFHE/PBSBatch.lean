module

public import FormalProof4FHE.TFHE.PBSCipher
public import FormalProof4FHE.TFHE.PBSWordLaw

@[expose] public section

/-!
# Reusing a PBS guarantee

A union bound suffices for a fixed batch with arbitrary dependence
between calls. For a sequence that reads earlier outputs, the second
theorem uses a fresh, independent word tape at each step. Its one-step
hypothesis has to hold for every valid state.
-/

open MeasureTheory ProbabilityTheory

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words

noncomputable section

variable {n bits : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- No independence between the calls is needed. -/
theorem batch (bad : Fin n → Ω → Prop)
    (h : ∀ i, μ.real {ω | bad i ω} ≤ 1 / 2^bits) :
    μ.real {ω | ∃ i, bad i ω} ≤ n / 2^bits := by
  let s (i : Fin n) := {ω | bad i ω}
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le Finset.univ s).trans
    ((Finset.sum_le_sum fun i _ => h i).trans ?_))
  · rintro ω ⟨i,hi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
  · simp [div_eq_mul_inv]

theorem batch_budget {target extra : ℕ} (h : n ≤ 2^extra) :
    (n:ℝ) / 2^(target+extra) ≤ 1 / 2^target := by
  rw [pow_add, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (by exact_mod_cast h))
    (by positivity)

variable {W : Type*} [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
  [Nonempty W] (ν : Measure W) [IsProbabilityMeasure ν]

/-- Keep all other coordinates fixed and integrate the conditional
upper bound for coordinate `i`. -/
theorem step_average (i : Fin n) (bad : (Fin n → W) → Prop)
    (h : ∀ x, ν.real {w | bad (Function.update x i w)} ≤ 1 / 2^bits) :
    (Measure.pi (fun _ : Fin n => ν)).real {x | bad x} ≤ 1 / 2^bits := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => W) i
    have hp := MeasurePreserving.symm e (measurePreserving_piFinSuccAbove (fun _ => ν) i)
    have hb : MeasurableSet {x | bad x} := (Set.to_countable _).measurableSet
    rw [← hp.measureReal_preimage hb.nullMeasurableSet, measureReal_def,
      Measure.prod_apply_symm (hp.measurable hb)]
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine le_trans (b := ∫⁻ _ : Fin m → W, ENNReal.ofReal (1 / 2^bits)
      ∂Measure.pi (fun _ => ν)) ?_ (by simp)
    apply lintegral_mono
    intro y
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have he (w : W) : e.symm (w,y) = Function.update (e.symm (w₀,y)) i w := by
      apply e.injective
      rw [e.apply_symm_apply]
      have hy := e.apply_symm_apply (w₀,y)
      apply Prod.ext
      · change w = Function.update (e.symm (w₀,y)) i w i
        rw [Function.update_self]
      · funext j
        change y j = Function.update (e.symm (w₀,y)) i w (i.succAbove j)
        rw [Function.update_of_ne (Fin.succAbove_ne i j)]
        exact (congrFun (congrArg Prod.snd hy) j).symm
    dsimp only
    rw [ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
    change ν.real {w | bad (e.symm (w,y))} ≤ _
    have he' : {w | bad (e.symm (w,y))} =
        {w | bad (Function.update (e.symm (w₀,y)) i w)} := by
      ext w
      simp only [Set.mem_ofPred_eq]
      rw [he w]
    rw [he']
    exact h _

variable {S : Type*}

/-- The state after `j` steps, clamped to the length of the program. -/
def runSteps (init : S) (step : Fin n → S → W → S) (x : Fin n → W) : ℕ → S :=
  states init (fun i s => step i s (x i))

omit [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W] [Nonempty W] in
private theorem runSteps_update (init : S) (step : Fin n → S → W → S)
    (x : Fin n → W) (i : Fin n) (w : W) (j : ℕ) (h : j ≤ i.val) :
    runSteps init step (Function.update x i w) j = runSteps init step x j := by
  unfold runSteps
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj : j < n := by omega
    have hn : (⟨j,hj⟩ : Fin n) ≠ i := fun he => (Nat.ne_of_lt h) (congrArg Fin.val he)
    rw [states, states, dite_eq_left hj, dite_eq_left hj, ih (by omega), Function.update_of_ne hn]

/-- Bound the probability of ever losing an invariant. At a transition
the state is determined by the past, and only the next tape is fresh. -/
theorem sequence_bound (init : S) (step : Fin n → S → W → S) (good : S → Prop)
    (start : good init)
    (bound : ∀ i s, good s → ν.real {w | ¬ good (step i s w)} ≤ 1 / 2^bits) :
    (Measure.pi (fun _ : Fin n => ν)).real
      {x | ∃ j ≤ n, ¬ good (runSteps init step x j)} ≤ n / 2^bits := by
  let bad (i : Fin n) (x : Fin n → W) :=
    good (runSteps init step x i.val) ∧ ¬ good (runSteps init step x (i.val+1))
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (batch bad ?_)
  · rintro x ⟨j,hj,hfail⟩
    by_contra h
    have hold : ∀ k ≤ n, good (runSteps init step x k) := by
      intro k hk
      induction k with
      | zero => exact start
      | succ k ih =>
        by_contra hbad
        exact h ⟨⟨k,hk⟩, ih (by omega), hbad⟩
    exact hfail (hold j hj)
  intro i
  apply step_average
  intro x
  let s := runSteps init step x i.val
  have hstep (w : W) : bad i (Function.update x i w) ↔
      good s ∧ ¬ good (step i s w) := by
    have he (y : Fin n → W) : runSteps init step y (i.val+1) =
        step i (runSteps init step y i.val) (y i) := by
      rw [runSteps, states, dite_eq_left i.isLt]
    unfold bad
    rw [he, runSteps_update init step x i w i.val le_rfl, Function.update_self]
  by_cases hs : good s
  · refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (bound i s hs)
    exact fun w hw => ((hstep w).mp hw).2
  · simp only [hstep, hs, false_and, Set.ofPred_false, measureReal_empty]
    positivity

namespace Native

open FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier

variable {p : Params} {u w d m : ℕ} {k c : ℕ} {ε : ℝ} {conv : Conversion}

/-- A fixed batch can use exactly the same sampled keys throughout.
Each input and its whole query must be fixed before sampling them. -/
structure Query (s : Setup p) (w d : ℕ) where
  ct : Cipher
  lut : LUT
  center : ℤ
  desired : Bool
  window : Window lut center desired
  input : Within (phase s ct) center ((w:ℝ)/d)

theorem fixedBatch (lib : Library p) (s : Setup p) (hp : valid p = true)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (queries : Fin n → Query s w d) :
    (keyLaw rows).real {x | ∃ i, ¬ Within
      (phase s (process lib s hp (queries i).ct (words x) (queries i).lut))
      (encodeWord (queries i).desired) (1/(d:ℝ))} ≤ n / 2^bits :=
  batch _ (fun i => restores lib s hp ok hl hn rows h hc hu
    (queries i).window (queries i).ct (queries i).input)

/-- A register pairs a specification bit with an actual ciphertext.
Only the ciphertext is read during homomorphic evaluation. -/
abbrev Registers (m : ℕ) := Fin m → Bool × Cipher

def ValidRegisters (s : Setup p) (d : ℕ) (r : Registers m) : Prop :=
  ∀ j, Within (phase s (r j).2) (encodeWord (r j).1) (1/(d:ℝ))

inductive Operation (m : ℕ)
  | refresh (i : Fin m)
  | binary (g : Gate) (i j : Fin m)

namespace Operation

def weight : Operation m → ℕ
  | .refresh _ => 1
  | .binary g _ _ => g.weight

def expected (r : Registers m) : Operation m → Bool
  | .refresh i => (r i).1
  | .binary g i j => g.truth (r i).1 (r j).1

def center (r : Registers m) : Operation m → ℤ
  | .refresh i => encodeWord (r i).1
  | .binary g i j => g.center (r i).1 (r j).1

def operand (r : Registers m) : Operation m → Cipher
  | .refresh i => (r i).2
  | .binary g i j => combine g (r i).2 (r j).2

theorem window (op : Operation m) (r : Registers m) :
    Window positive (op.center r) (op.expected r) := by
  cases op with
  | refresh i => exact refreshWindow _
  | binary g i j => exact g.window _ _

theorem input (op : Operation m) {r : Registers m} {s : Setup p}
    (hr : ValidRegisters s d r) (hw : op.weight ≤ w) :
    Within (phase s (op.operand r)) (op.center r) ((w:ℝ)/d) := by
  have hc : Within (phase s (op.operand r)) (op.center r) ((op.weight:ℝ)/d) := by
    cases op with
    | refresh i => simpa only [weight, operand, center, Nat.cast_one] using hr i
    | binary g i j => exact gate_margin g (hr i) (hr j)
  obtain ⟨e,he,hr⟩ := hc
  exact ⟨e, he, hr.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hw) (by positivity))⟩

end Operation

structure Instruction (p : Params) (m : ℕ) where
  setup : Setup p
  dest : Fin m
  op : Operation m

/-- The reference bit is updated by the truth table. Ciphertext
arithmetic and the reference computation have disjoint inputs. -/
def Instruction.run (q : Instruction p m) (lib : Library p) (hp : valid p = true)
    (r : Registers m) (x : WordTape p) : Registers m :=
  Function.update r q.dest (q.op.expected r,
    process lib q.setup hp (q.op.operand r) (values x) positive)

abbrev keyWords (rows : RowLaws p) := (keyLaw rows).map toWords

instance keyWords_prob (rows : RowLaws p) : IsProbabilityMeasure (keyWords rows) :=
  (Measure.isProbabilityMeasure_map_iff (toWords_measurable p).aemeasurable).mpr inferInstance

theorem Instruction.step (q : Instruction p m) (lib : Library p) (s : Setup p) (hp : valid p = true)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (hs : q.setup.highKey = s.highKey) (hw : q.op.weight ≤ w)
    (r : Registers m) (hr : ValidRegisters s d r) :
    (keyWords rows).real {x | ¬ ValidRegisters s d (q.run lib hp r x)} ≤ 1 / 2^bits := by
  have same (ct : Cipher) : phase q.setup ct = phase s ct := by simp only [phase, hs]
  have hr' : ValidRegisters q.setup d r := by simpa only [ValidRegisters, same] using hr
  have hh := restores lib q.setup hp ok hl hn rows h hc hu (q.op.window r) _
    (q.op.input hr' hw)
  have hm : MeasurableSet {x | ¬ ValidRegisters s d (q.run lib hp r x)} :=
    (Set.to_countable _).measurableSet
  rw [keyWords, measureReal_def, Measure.map_apply (toWords_measurable p) hm]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hh
  intro t ht
  have ht' : ¬ ValidRegisters s d (q.run lib hp r (toWords t)) := ht
  intro hg
  apply ht'
  intro j
  by_cases hj : j = q.dest
  · rw [hj, run, Function.update_self, values_eq, ← same]
    exact hg
  · rw [run, Function.update_of_ne hj]
    exact hr j

theorem ValidRegisters.decode {r : Registers m} {s : Setup p} (hr : ValidRegisters s d r)
    (hd : 8 < d) (i : Fin m) :
    decodeWord (reduce (phase s (r i).2)) = (r i).1 :=
  Within.sign ((close_congr (reduce_mod _)).mp (hr i)) hd

/-- The entire program shares the same high secret. Each operation can
have different public masks, and its evaluation-key errors are redrawn.
The bound covers all intermediate and final registers together. -/
theorem program (lib : Library p) (s : Setup p) (hp : valid p = true)
    (ok : (Search.Goal.renew w d).check p bits u = true)
    (hl : p.lowBits = 16) (hn : 0 < switched p) (rows : RowLaws p)
    (h : Accurate lib ε conv) (hc : Caps p ε k c conv) (hu : componentBudget p k c ≤ u)
    (code : Fin n → Instruction p m) (hs : ∀ i, (code i).setup.highKey = s.highKey)
    (hw : ∀ i, (code i).op.weight ≤ w)
    (init : Registers m) (hr : ValidRegisters s d init) :
    (Measure.pi (fun _ : Fin n => keyWords rows)).real {x | ∃ j ≤ n, ¬ ValidRegisters s d
      (runSteps init (fun i => (code i).run lib hp) x j)} ≤ n / 2^bits :=
  sequence_bound _ _ _ _ hr (fun i => (code i).step lib s hp ok hl hn rows h hc hu (hs i) (hw i))

end Native
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words
