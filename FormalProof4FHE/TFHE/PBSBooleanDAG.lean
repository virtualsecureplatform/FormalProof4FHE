module
public import FormalProof4FHE.TFHE.PBSFringeWideCheck
public import FormalProof4FHE.TFHE.PBSReuseCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

/-!
# Certified Boolean + MUX DAGs over stock TFHEpp (`Circuit.BooleanDAG`)

1. `FringeWide.checkCone` / `FringeWide.verifyCone`: decidable certificate checker for
   unbounded-size NAND programs whose per-gate ancestor cones have `≤ 2,941` distinct gates
   (`42 ≤ d ≤ 77`), yielding `(stockLaw rows (n+1)).real (Program.failure ...) ≤ g.length / 2^40`.
2. `BooleanDAG`: arbitrary acyclic circuits over all 10 TFHEpp 2-input Boolean gates
   (`nand, nor, xnor, andGate, orGate, xorGate, andNY, andYN, orNY, orYN`), unary `notGate`,
   and 3-input `mux`, with a verified lowering to `Program` (`List Op`):
   - `lower_valid`: lowered NAND program satisfies `Program.valid`,
   - `lower_plaintext`: every high-level wire `k` evaluates to the exact Boolean/MUX semantics
     on wire `wireMap N ops k` of the lowered NAND program,
   - `certified_wide`, `certified_cone`, `certified_reuse_joint42`, `certified_reuse_perGate`:
     end-to-end `stockLaw` failure-probability theorems (unconditional bounded-size,
     unconditional unbounded-size bounded-cone, and conditional arbitrary-size KSK reuse).
-/

namespace Circuit.FringeWide

/-- Decidable certificate check for arbitrary-size NAND programs whose per-gate ancestor
cones have `≤ 2,941` distinct gates (`42 ≤ d ≤ 77`). -/
def checkCone (N d : ℕ) (g : List Op) : Bool :=
  decide (0 < N ∧ 42 ≤ d ∧ d ≤ 77) && Inspect.legal N g &&
    allPaidWide (N - 1) (Inspect.program N g)

structure ConePassed (N d : ℕ) (g : List Op) : Prop where
  checked : checkCone N d g = true

theorem verifyCone {n d : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (g : List Op) (h : checkCone (n + 1) d g = true) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t d g)) ≤
      g.length * (1 / 2 ^ 40) := by
  simp only [checkCone, Bool.and_eq_true, decide_eq_true_eq, Inspect.valid,
    Inspect.equivalent, Nat.add_sub_cancel] at h
  obtain ⟨⟨⟨_, hd, hu⟩, hv⟩, hp⟩ := h
  have heq : Set.ofPred (Program.failure bits t d g) =
      Set.ofPred (Tilt.failure bits t d (Program.program (n + 1) g)) := by
    ext v
    exact Program.equivalent bits t g hv v
  rw [heq]
  simpa only [Program.length_program] using cone_cover_per77 bits rows t hd hu _ hp

theorem certifiedCone {n d : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (g : List Op) (h : ConePassed (n + 1) d g) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Program.failure bits t d g)) ≤
      g.length * (1 / 2 ^ 40) :=
  verifyCone bits rows t g h.checked

end Circuit.FringeWide

namespace Circuit.BooleanDAG
open Double Triple.Dormant Fiber

/-- High-level Boolean + MUX circuit operations: all 10 TFHEpp 2-input Boolean gates,
unary `notGate`, and 3-input `mux c t f` (`if c then t else f`). -/
inductive BoolOp where
  | gate (g : Gate) (i j : ℕ)
  | notGate (i : ℕ)
  | mux (c t f : ℕ)
  deriving Repr

/-- Plaintext semantics of a single `BoolOp` given prior wire values. -/
def BoolOp.eval (w : ℕ → Bool) : BoolOp → Bool
  | .gate g i j => g.truth (w i) (w j)
  | .notGate i => !(w i)
  | .mux c t f => if w c then w t else w f

/-- Acyclicity check for a single `BoolOp` when `limit` wires already exist. -/
def BoolOp.legal (limit : ℕ) : BoolOp → Prop
  | .gate _ i j => i < limit ∧ j < limit
  | .notGate i => i < limit
  | .mux c t f => c < limit ∧ t < limit ∧ f < limit

instance BoolOp.decLegal (limit : ℕ) (op : BoolOp) : Decidable (op.legal limit) := by
  cases op <;> simp only [BoolOp.legal] <;> infer_instance

/-- Legal reverse-ordered high-level operation list. -/
def legalRev (N : ℕ) : List BoolOp → Prop
  | [] => True
  | op :: ops => op.legal (N + ops.length) ∧ legalRev N ops

instance decLegalRev (N : ℕ) (ops : List BoolOp) : Decidable (legalRev N ops) := by
  induction ops with
  | nil => exact isTrue trivial
  | cons op ops ih => rw [legalRev]; infer_instance

/-- External forward-ordered validity check (`ops[0]` reads wires `< N`, etc.). -/
def valid (N : ℕ) (ops : List BoolOp) : Prop := legalRev N ops.reverse

instance decValid (N : ℕ) (ops : List BoolOp) : Decidable (valid N ops) :=
  decLegalRev N ops.reverse

/-- Direct plaintext evaluation of a reverse-ordered `BoolOp` list. -/
def evalRev (N : ℕ) (input : ℕ → Bool) : List BoolOp → ℕ → Bool
  | [] => input
  | op :: ops =>
    let p := evalRev N input ops
    fun j => if j = N + ops.length then op.eval p else p j

/-- External plaintext evaluation of a forward-ordered Boolean + MUX DAG. -/
def plaintext {n : ℕ} (bits : Fin (n + 1) → Bool) (ops : List BoolOp) : ℕ → Bool :=
  evalRev (n + 1) (Shared.Circuit.source bits) ops.reverse

/-- Forward-ordered NAND expansion of a single `BoolOp` starting at fresh NAND wire `w`,
using `m` to map high-level wire indices to lowered NAND wire indices. -/
def expandOp (w : ℕ) (m : ℕ → ℕ) : BoolOp → List Op
  | .notGate i =>
      let a := m i
      [(a, a)]
  | .gate .nand i j =>
      let a := m i; let b := m j
      [(a, b)]
  | .gate .andGate i j =>
      let a := m i; let b := m j
      [(a, b), (w, w)]
  | .gate .orGate i j =>
      let a := m i; let b := m j
      [(a, a), (b, b), (w, w + 1)]
  | .gate .nor i j =>
      let a := m i; let b := m j
      [(a, a), (b, b), (w, w + 1), (w + 2, w + 2)]
  | .gate .orNY i j =>
      let a := m i; let b := m j
      [(b, b), (a, w)]
  | .gate .orYN i j =>
      let a := m i; let b := m j
      [(a, a), (w, b)]
  | .gate .andNY i j =>
      let a := m i; let b := m j
      [(a, a), (w, b), (w + 1, w + 1)]
  | .gate .andYN i j =>
      let a := m i; let b := m j
      [(b, b), (a, w), (w + 1, w + 1)]
  | .gate .xorGate i j =>
      let a := m i; let b := m j
      [(a, b), (a, w), (b, w), (w + 1, w + 2)]
  | .gate .xnor i j =>
      let a := m i; let b := m j
      [(a, b), (a, w), (b, w), (w + 1, w + 2), (w + 3, w + 3)]
  | .mux c t f =>
      let vc := m c; let vt := m t; let vf := m f
      [(vc, vt), (vc, vc), (w + 1, vf), (w, w + 2)]

/-- Number of NAND gates emitted for a single `BoolOp`. -/
def expandSize : BoolOp → ℕ
  | .notGate _ => 1
  | .gate .nand _ _ => 1
  | .gate .andGate _ _ => 2
  | .gate .orGate _ _ => 3
  | .gate .nor _ _ => 4
  | .gate .orNY _ _ => 2
  | .gate .orYN _ _ => 2
  | .gate .andNY _ _ => 3
  | .gate .andYN _ _ => 3
  | .gate .xorGate _ _ => 4
  | .gate .xnor _ _ => 5
  | .mux _ _ _ => 4

theorem expandOp_length (w : ℕ) (m : ℕ → ℕ) (op : BoolOp) :
    (expandOp w m op).length = expandSize op := by
  cases op with
  | notGate _ => rfl
  | mux _ _ _ => rfl
  | gate g _ _ => cases g <;> rfl

theorem expandSize_pos (op : BoolOp) : 0 < expandSize op := by
  cases op with
  | notGate _ => simp [expandSize]
  | mux _ _ _ => simp [expandSize]
  | gate g _ _ => cases g <;> simp [expandSize]

/-- Reverse-ordered lowering returning `(loweredRev, wireMap)`.
`loweredRev` is the reverse-ordered NAND list (matching `Program.legal` / `Program.evaluate`),
and `wireMap k` is the lowered NAND wire index carrying high-level wire `k`. -/
def lowerRev (N : ℕ) : List BoolOp → List Op × (ℕ → ℕ)
  | [] => ([], id)
  | op :: ops =>
    let (acc, m) := lowerRev N ops
    let w := N + acc.length
    let extra := expandOp w m op
    let outWire := w + extra.length - 1
    (extra.reverse ++ acc, fun j => if j = N + ops.length then outWire else m j)

/-- Forward-ordered lowered NAND `Program` (`List Op`). -/
def lower (N : ℕ) (ops : List BoolOp) : List Op :=
  (lowerRev N ops.reverse).1.reverse

/-- Map from high-level wire index `j < N + ops.length` to its corresponding wire index
in `lower N ops`. Primary inputs `j < N` map to themselves. -/
def wireMap (N : ℕ) (ops : List BoolOp) : ℕ → ℕ :=
  (lowerRev N ops.reverse).2

theorem lower_reverse (N : ℕ) (ops : List BoolOp) :
    (lower N ops).reverse = (lowerRev N ops.reverse).1 :=
  List.reverse_reverse _

private theorem eval_cons_old (N : ℕ) (input : ℕ → Bool) (o : Op) (acc : List Op)
    (j : ℕ) (hj : j < N + acc.length) :
    Program.evaluate N Gate.nand.truth input (o :: acc) j =
      Program.evaluate N Gate.nand.truth input acc j := by
  simp only [Program.evaluate, Nat.ne_of_lt hj, ↓reduceIte]

private theorem eval_cons_new (N : ℕ) (input : ℕ → Bool) (o : Op) (acc : List Op) :
    Program.evaluate N Gate.nand.truth input (o :: acc) (N + acc.length) =
      Gate.nand.truth
        (Program.evaluate N Gate.nand.truth input acc o.1)
        (Program.evaluate N Gate.nand.truth input acc o.2) := by
  simp only [Program.evaluate, ↓reduceIte]

private theorem eval_append_old (N : ℕ) (input : ℕ → Bool) (extra acc : List Op)
    (j : ℕ) (hj : j < N + acc.length) :
    Program.evaluate N Gate.nand.truth input (extra ++ acc) j =
      Program.evaluate N Gate.nand.truth input acc j := by
  induction extra with
  | nil => rfl
  | cons o es ih =>
    rw [List.cons_append]
    have hlt : j < N + (es ++ acc).length := by simp only [List.length_append]; omega
    rw [eval_cons_old N input o (es ++ acc) j hlt]
    exact ih

private theorem eval_push_eq (N : ℕ) (input : ℕ → Bool) (o : Op) (acc : List Op)
    (j : ℕ) (h : j = N + acc.length) :
    Program.evaluate N Gate.nand.truth input (o :: acc) j =
      Gate.nand.truth
        (Program.evaluate N Gate.nand.truth input acc o.1)
        (Program.evaluate N Gate.nand.truth input acc o.2) := by
  subst h; exact eval_cons_new N input o acc

private theorem eval_push_ne (N : ℕ) (input : ℕ → Bool) (o : Op) (acc : List Op)
    (j : ℕ) (h : j ≠ N + acc.length) :
    Program.evaluate N Gate.nand.truth input (o :: acc) j =
      Program.evaluate N Gate.nand.truth input acc j := by
  simp only [Program.evaluate, h, ↓reduceIte]

private theorem expandOp_legal_and_eval (N : ℕ) (input : ℕ → Bool) (acc : List Op)
    (ha : Program.legal N acc) (m : ℕ → ℕ) (p : ℕ → Bool) (limit : ℕ)
    (hm_lt : ∀ j < limit, m j < N + acc.length)
    (hm_eq : ∀ j < limit, Program.evaluate N Gate.nand.truth input acc (m j) = p j)
    (op : BoolOp) (hop : op.legal limit) :
    let w := N + acc.length
    let extra := expandOp w m op
    Program.legal N (extra.reverse ++ acc) ∧
    Program.evaluate N Gate.nand.truth input (extra.reverse ++ acc) (w + extra.length - 1) =
      op.eval p := by
  set w := N + acc.length with hw_def
  cases op with
  | notGate i =>
    have hi : m i < w := hm_lt i hop
    have hpi := hm_eq i hop
    refine ⟨?_, ?_⟩
    · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        Program.legal, ← hw_def]
      exact ⟨⟨hi, hi⟩, ha⟩
    · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.length_cons, List.length_nil, BoolOp.eval]
      rw [eval_push_eq _ _ _ _ _ (by omega), hpi]
      cases p i <;> rfl
  | mux c t f =>
    obtain ⟨hc, ht, hf⟩ := hop
    have hvc : m c < w := hm_lt c hc
    have hvt : m t < w := hm_lt t ht
    have hvf : m f < w := hm_lt f hf
    have hpc := hm_eq c hc
    have hpt := hm_eq t ht
    have hpf := hm_eq f hf
    refine ⟨?_, ?_⟩
    · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, Program.legal, List.length_cons, ← hw_def]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hvc, hvt⟩, ha⟩
    · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
      rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
      rw [eval_push_ne _ _ _ _ w (by simp only [List.length_cons]; omega)]
      rw [eval_push_ne _ _ _ _ w (by simp only [List.length_cons]; omega)]
      rw [eval_push_eq _ _ _ _ w (by omega)]
      rw [eval_push_eq _ _ _ _ (w + 2) (by simp only [List.length_cons]; omega)]
      rw [eval_push_eq _ _ _ _ (w + 1) (by simp only [List.length_cons]; omega)]
      rw [eval_push_ne _ _ _ _ (m c) (by omega)]
      rw [eval_push_ne _ _ _ _ (m f) (by simp only [List.length_cons]; omega)]
      rw [eval_push_ne _ _ _ _ (m f) (by omega)]
      rw [hpc, hpt, hpf]
      cases p c <;> cases p t <;> cases p f <;> rfl
  | gate g i j =>
    obtain ⟨hi, hj⟩ := hop
    have hva : m i < w := hm_lt i hi
    have hvb : m j < w := hm_lt j hj
    have hpa := hm_eq i hi
    have hpb := hm_eq j hj
    cases g with
    | nand =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          Program.legal, ← hw_def]
        exact ⟨⟨hva, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by omega), hpa, hpb]
    | andGate =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨hva, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | orGate =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hva, hva⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ w (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [eval_push_eq _ _ _ _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ (m j) (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | nor =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hva, hva⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ (w + 2) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ w (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [eval_push_eq _ _ _ _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ (m j) (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | orNY =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨hvb, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ (m i) (by omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | orYN =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨hva, hva⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [eval_push_ne _ _ _ _ (m j) (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | andNY =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hva, hva⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [eval_push_ne _ _ _ _ (m j) (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | andYN =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hvb, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ _ _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ _ _ (m i) (by omega)]
        rw [eval_push_eq _ _ _ _ w (by omega)]
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | xorGate =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨hva, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        dsimp only
        rw [eval_push_ne _ _ (m j, w) _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m i, w) _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m j, w) _ (w + 2) (by simp only [List.length_cons]; omega)]
        dsimp only
        rw [eval_push_ne _ _ (m i, w) _ (m j) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ (m i, m j) acc (m j) (by omega)]
        rw [eval_push_ne _ _ (m i, m j) acc (m i) (by omega)]
        rw [eval_push_ne _ _ (m i, w) _ w (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m i, m j) acc w (by omega)]
        dsimp only
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl
    | xnor =>
      refine ⟨?_, ?_⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Program.legal, List.length_cons, ← hw_def]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨hva, hvb⟩, ha⟩
      · simp only [expandOp, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.length_cons, List.length_nil, BoolOp.eval]
        rw [eval_push_eq _ _ _ _ _ (by simp only [List.length_cons]; omega)]
        dsimp only
        rw [eval_push_eq _ _ (w + 1, w + 2) _ (w + 3) (by simp only [List.length_cons]; omega)]
        dsimp only
        rw [eval_push_ne _ _ (m j, w) _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m i, w) _ (w + 1) (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m j, w) _ (w + 2) (by simp only [List.length_cons]; omega)]
        dsimp only
        rw [eval_push_ne _ _ (m i, w) _ (m j) (by simp only [List.length_cons]; omega)]
        rw [eval_push_ne _ _ (m i, m j) acc (m j) (by omega)]
        rw [eval_push_ne _ _ (m i, m j) acc (m i) (by omega)]
        rw [eval_push_ne _ _ (m i, w) _ w (by simp only [List.length_cons]; omega)]
        rw [eval_push_eq _ _ (m i, m j) acc w (by omega)]
        dsimp only
        rw [hpa, hpb]
        cases p i <;> cases p j <;> rfl

/-- Master semantic-preservation invariant for `lowerRev`:
1. The lowered NAND program is legal,
2. Every high-level wire `j < N + ops.length` maps to a valid lowered wire `< N + lowered.length`,
3. Every high-level output wire `j ≥ N` maps to a lowered output wire `≥ N`,
4. Every high-level wire `j < N + ops.length` evaluates to the exact Boolean/MUX truth value. -/
theorem lowerRev_sound (N : ℕ) (input : ℕ → Bool) (ops : List BoolOp) (hl : legalRev N ops) :
    let res := lowerRev N ops
    Program.legal N res.1 ∧
    (∀ j < N + ops.length, res.2 j < N + res.1.length) ∧
    (∀ j, N ≤ j → j < N + ops.length → N ≤ res.2 j) ∧
    (∀ j < N + ops.length,
      Program.evaluate N Gate.nand.truth input res.1 (res.2 j) = evalRev N input ops j) := by
  induction ops with
  | nil =>
    refine ⟨trivial, ?_, ?_, ?_⟩
    · intro j hj; simpa [lowerRev] using hj
    · intro j hj1 hj2; simp at hj2; omega
    · intro j _; rfl
  | cons op ops ih =>
    obtain ⟨hop, hrest⟩ := hl
    obtain ⟨hleg, hlt, hge, hev⟩ := ih hrest
    set acc := (lowerRev N ops).1 with hacc
    set m := (lowerRev N ops).2 with hm
    set extra := expandOp (N + acc.length) m op with hextra
    have hpos : 0 < extra.length := by
      rw [hextra, expandOp_length]; exact expandSize_pos op
    have hstep := expandOp_legal_and_eval N input acc hleg m (evalRev N input ops)
      (N + ops.length) hlt hev op hop
    have hres_eq : lowerRev N (op :: ops) =
        (extra.reverse ++ acc, fun j => if j = N + ops.length then N + acc.length + extra.length - 1 else m j) := by
      simp only [lowerRev, hacc, hm, hextra]
    rw [hres_eq]
    refine ⟨hstep.1, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only
      by_cases hje : j = N + ops.length
      · simp only [hje, ↓reduceIte, List.length_append, List.length_reverse]; omega
      · simp only [hje, ↓reduceIte, List.length_append, List.length_reverse]
        have hj' : j < N + ops.length := by simp only [List.length_cons] at hj; omega
        have := hlt j hj'
        omega
    · intro j hj1 hj2
      dsimp only
      by_cases hje : j = N + ops.length
      · simp only [hje, ↓reduceIte]; omega
      · simp only [hje, ↓reduceIte]
        have hj' : j < N + ops.length := by simp only [List.length_cons] at hj2; omega
        exact hge j hj1 hj'
    · intro j hj
      dsimp only
      by_cases hje : j = N + ops.length
      · simp only [hje, ↓reduceIte, evalRev]
        exact hstep.2
      · simp only [hje, ↓reduceIte, evalRev]
        have hj' : j < N + ops.length := by simp only [List.length_cons] at hj; omega
        rw [eval_append_old N input extra.reverse acc (m j) (hlt j hj')]
        exact hev j hj'

theorem lower_valid (N : ℕ) (ops : List BoolOp) (hv : valid N ops) :
    Program.valid N (lower N ops) := by
  unfold Program.valid
  rw [lower_reverse]
  exact (lowerRev_sound N (fun _ => false) ops.reverse hv).1

theorem lower_plaintext {n : ℕ} (bits : Fin (n + 1) → Bool) (ops : List BoolOp)
    (hv : valid (n + 1) ops) (j : ℕ) (hj : j < n + 1 + ops.length) :
    Program.plaintext bits (lower (n + 1) ops) (wireMap (n + 1) ops j) =
      plaintext bits ops j := by
  unfold Program.plaintext plaintext wireMap
  rw [lower_reverse]
  have hj' : j < n + 1 + ops.reverse.length := by rwa [List.length_reverse]
  exact (lowerRev_sound (n + 1) (Shared.Circuit.source bits) ops.reverse hv).2.2.2 j hj'

/-- High-level ciphertext wire `j` of a Boolean + MUX DAG executed on stock TFHEpp
via its verified NAND lowering. -/
def ciphertext {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles)
    (ops : List BoolOp) (v : Batch (n + 1)) (j : ℕ) : Cipher :=
  Program.ciphertext bits t (lower (n + 1) ops) v (wireMap (n + 1) ops j)

/-- High-level failure event: some output wire `j ∈ [n+1, n+1+ops.length)` fails its
strict `1/d`-turn accuracy guarantee relative to the direct Boolean/MUX plaintext `plaintext`. -/
def failure {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles) (d : ℕ)
    (ops : List BoolOp) (v : Batch (n + 1)) : Prop :=
  ∃ j, n + 1 ≤ j ∧ j < n + 1 + ops.length ∧
    ¬ Tilt.wordOK d (secret v.1) (ciphertext bits t ops v j) (plaintext bits ops j)

/-- Failure of the high-level Boolean + MUX DAG implies failure of the lowered NAND `Program`. -/
theorem failure_subset {n : ℕ} (bits : Fin (n + 1) → Bool) (t : Twiddles) (d : ℕ)
    (ops : List BoolOp) (hv : valid (n + 1) ops) :
    Set.ofPred (failure bits t d ops) ⊆
      Set.ofPred (Program.failure bits t d (lower (n + 1) ops)) := by
  intro v ⟨j, hj1, hj2, hbad⟩
  have hsound := lowerRev_sound (n + 1) (Shared.Circuit.source bits) ops.reverse hv
  have hj2' : j < n + 1 + ops.reverse.length := by rwa [List.length_reverse]
  have hlt := hsound.2.1 j hj2'
  have hge := hsound.2.2.1 j hj1 hj2'
  have heq := lower_plaintext bits ops hv j hj2
  refine ⟨wireMap (n + 1) ops j, hge, ?_, ?_⟩
  · simpa only [lower, wireMap, List.length_reverse] using hlt
  · rw [heq]
    exact hbad

/-- Unconditional whole-DAG certification (`≤ B / 2^40`, up to `3,000` lowered distinct NANDs)
for any Boolean + MUX DAG over unchanged `stockLaw`. -/
theorem certified_wide {n d B : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (ops : List BoolOp) (hv : valid (n + 1) ops)
    (h : FringeWide.Passed (n + 1) d B (lower (n + 1) ops)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (failure bits t d ops)) ≤ (B : ℝ) / 2 ^ 40 :=
  (measureReal_mono (failure_subset bits t d ops hv)).trans
    (FringeWide.certified bits rows t B (lower (n + 1) ops) h)

/-- Unconditional unbounded-size bounded-cone certification (`≤ lowered.length / 2^40`,
`42 ≤ d ≤ 77`) for any Boolean + MUX DAG whose lowered ancestor cones have `≤ 2,941` gates. -/
theorem certified_cone {n d : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (ops : List BoolOp) (hv : valid (n + 1) ops)
    (h : FringeWide.ConePassed (n + 1) d (lower (n + 1) ops)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (failure bits t d ops)) ≤
      (lower (n + 1) ops).length * (1 / 2 ^ 40) :=
  (measureReal_mono (failure_subset bits t d ops hv)).trans
    (FringeWide.certifiedCone bits rows t (lower (n + 1) ops) h)

/-- Conditional arbitrary-size joint `2^-40` certification (up to `2^149` distinct lowered NANDs,
`d = 42`) for any Boolean + MUX DAG over unchanged `stockLaw`. -/
theorem certified_reuse_joint42 {n : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (t : Twiddles) (ops : List BoolOp) (hv : valid (n + 1) ops)
    (hm : (Cone.distinct n (Program.program (n + 1) (lower (n + 1) ops))).length ≤ 2 ^ 149)
    (hadv : Reuse.distinguish t 42 bits rows
      (Cone.distinct n (Program.program (n + 1) (lower (n + 1) ops))) ≤ 1 / 2 ^ 41) :
    (stockLaw rows (n + 1)).real (Set.ofPred (failure bits t 42 ops)) ≤ 1 / 2 ^ 40 :=
  (measureReal_mono (failure_subset bits t 42 ops hv)).trans
    (Reuse.program_joint40_42 t bits rows (lower (n + 1) ops) (lower_valid (n + 1) ops hv) hm hadv)

/-- Conditional arbitrary-size per-gate `lowered.length / 2^40` certification (`42 ≤ d ≤ 72`)
for any Boolean + MUX DAG over unchanged `stockLaw`. -/
theorem certified_reuse_perGate {n d : ℕ} (hd : 42 ≤ d) (hu : d ≤ 72)
    (bits : Fin (n + 1) → Bool) (rows : RowLaws stock) (t : Twiddles)
    (ops : List BoolOp) (hv : valid (n + 1) ops)
    (hadv : Reuse.distinguish t 72 bits rows
      (Cone.distinct n (Program.program (n + 1) (lower (n + 1) ops))) ≤
      (Cone.distinct n (Program.program (n + 1) (lower (n + 1) ops))).length * (1 / 2 ^ 41)) :
    (stockLaw rows (n + 1)).real (Set.ofPred (failure bits t d ops)) ≤
      (lower (n + 1) ops).length * (1 / 2 ^ 40) :=
  (measureReal_mono (failure_subset bits t d ops hv)).trans
    (Reuse.program_perGate40 t bits rows d hd hu (lower (n + 1) ops)
      (lower_valid (n + 1) ops hv) hadv)

end Circuit.BooleanDAG
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
