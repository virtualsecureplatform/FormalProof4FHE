module
public import FormalProof4FHE.TFHE.PBSMerge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

/-- Registers are numbered from newest to oldest. Every instruction
pushes one ciphertext and retains all prior wires for arbitrary fan-out. -/
structure Op where
  gate : Gate
  i : ℕ
  j : ℕ
  symm : gate.form.right = gate.form.left
  unit : |gate.form.right| ≤ 1

def push {α : Type} (x : α) (xs : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => xs i

def logic (bits : ℕ → Bool) : List Op → ℕ → Bool
  | [] => bits
  | op :: ops =>
    let prev := logic bits ops
    push (op.gate.truth (prev op.i) (prev op.j)) prev

variable (t : Twiddles) (s : Setup stock) (rows : RowLaws stock)

/-- The public evaluation algorithm takes a prepared key, encrypted inputs
and one precomputed encryption of torus zero per instruction. -/
def execute (ek : EvalKey) (input : ℕ → Cipher) :
    (ops : List Op) → (Fin ops.length → Cipher) → ℕ → Cipher
  | [], _ => input
  | op :: ops, z =>
    let prev := execute ek input ops (Fin.tail z)
    push (mergeGate t op.gate ek (z 0) (prev op.i) (prev op.j)) prev

variable (bits : ℕ → Bool) (C : Draw → ℕ → Cipher)

def wires (ops : List Op) (h : History ops.length) (v : Draw) :=
  execute t (prepare t (withRing s (splitMasks v.1).2) v.2.1) (C v) ops
    (fun i => zeroSample s (h i))

def validWires (ops : List Op) (h : History ops.length) (v : Draw) :=
  ∀ i, good (logic bits ops i) s (wires t s C ops h v i)

theorem cons_ok (op : Op) (ops : List Op) (h : History (op::ops).length) (v : Draw) :
    validWires t s bits C ops (Fin.tail h) v →
    good (logic bits (op::ops) 0) s
      (merged t op.gate s v (h 0) (wires t s C ops (Fin.tail h) v op.i)
        (wires t s C ops (Fin.tail h) v op.j)) →
    validWires t s bits C (op::ops) h v := by
  intro prev now i
  cases i with
  | zero => exact now
  | succ i => exact prev i

/-- A first failure can be charged to one instruction even when its
operands coincide or share an arbitrary part of their computation. -/
theorem bound (hk : FitsKey joint s) {q : ℝ} (hq : 0 ≤ q)
    (base : (experiment rows).real {v | ¬ ∀ i, good (bits i) s (C v i)} ≤ q)
    (ops : List Op) :
    (pathLaw rows ops.length).real {w | ¬ validWires t s bits C ops w.1 w.2} ≤
      q + ops.length * rate := by
  induction ops with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    apply average _ _ hq
    intro h
    exact base
  | cons op ops ih =>
    let A (w : History ops.length × Joint) := ¬ validWires t s bits C ops w.1 w.2.2.1
    let B (w : History ops.length × Joint) :=
      let p := wires t s C ops w.1 w.2.2.1
      let m := logic bits ops
      good (m op.i) s (p op.i) ∧ good (m op.j) s (p op.j) ∧
      ¬ good (op.gate.truth (m op.i) (m op.j)) s
        (merged t op.gate s w.2.2.1 (w.2.1,w.2.2.2) (p op.i) (p op.j))
    let μ := (history rows ops.length).prod (law rows)
    have ha : μ.real {w | A w} ≤ q + ops.length * rate := by
      rw [(priorLaw rows ops.length).measureReal_eq
        (p := fun w => ¬ validWires t s bits C ops w.1 w.2) ((Set.to_countable _).measurableSet)]
      exact ih
    have hb : μ.real {w | B w} ≤ rate := by
      apply average
      · norm_num [rate]
      intro h
      exact merge_bound t op.gate (logic bits ops op.i) (logic bits ops op.j) s rows hk
        op.symm op.unit (fun v => wires t s C ops h v op.i) (fun v => wires t s C ops h v op.j)
    have hu : μ.real {w | A w ∨ B w} ≤ q + (op::ops).length * rate :=
      (measureReal_union_le _ _).trans ((add_le_add ha hb).trans (by
        rw [List.length_cons,Nat.cast_succ]; exact le_of_eq (by ring)))
    rw [← (splitLaw rows ops.length).measureReal_eq (p := fun w => A w ∨ B w)
      ((Set.to_countable _).measurableSet)] at hu
    refine (measureReal_mono ?_).trans hu
    rintro ⟨h,v⟩ bad
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hp : validWires t s bits C ops (Fin.tail h) v := not_not.mp hn
    exact ⟨hp op.i,hp op.j,fun hc => bad (cons_ok t s bits C op ops h v hp hc)⟩

def nand (i j : ℕ) : Op := ⟨.nand,i,j,by decide,by decide⟩
def xorOps (i j : ℕ) : List Op :=
  [⟨.andGate,0,1,by decide,by decide⟩,
   ⟨.nand,i+1,j+1,by decide,by decide⟩,
   ⟨.orGate,i,j,by decide,by decide⟩]

theorem xor_truth (i j : ℕ) (ops : List Op) :
    logic bits (xorOps i j ++ ops) 0 = (logic bits ops i != logic bits ops j) := by
  simp only [xorOps,List.cons_append,List.nil_append,logic,push,Gate.truth]
  cases logic bits ops i <;> cases logic bits ops j <;> decide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared.Circuit
