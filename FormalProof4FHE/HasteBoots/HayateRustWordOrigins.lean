module
public import FormalProof4FHE.HasteBoots.HayateRustWordFlow

@[expose] public section
/-!
# Every live entry origin is a usize argument, including through loops and copies
-/
namespace FormalProof4FHE.HasteBoots.HayateRustWordOrigins

open HayateRustSource HayateRustMir
open HayateRustWordSites (expression reads)
open HayateRustWordFlow (entry endReads extra needed fresh calls)
open HayateRustTagOrigins (Origin update)
open HayateRustTagReads (prior before successors)
open HayateRustSource.Words (Expr)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d : Nat} {bb : Block} {term : Terminator}
    {stmt : Statement} {xs : List Statement} {ds : List Nat}
    {o : Origin} {op : Instruction} {pc n : Nat} {e : Expr}
/-- Follow only those entry origins which have no usize argument.
    Every live register must be independent of all such origins. -/
def mask (i : Nat) (o : Origin) : Origin :=
  fun d => (o d).filter fun k => !(wordInputs i).contains k

def Ready (i : Nat) (o : Origin) (ds : List Nat) :=
  HayateRustTagSafety.Ready (mask i o) ds

def Safe (i j : Nat) (term : Terminator) (k : Nat) (xs : List Statement) (o : Origin) :=
  ∃ ds, needed i j term k xs = some ds ∧ Ready i o ds

theorem origin (h : Ready i o ds) (mem : d ∈ ds) (src : o d = some n) :
    n ∈ wordInputs i := by
  have hd := h d mem
  apply Classical.byContradiction
  intro missing
  simp [mask,src,missing] at hd

theorem entry_words (top : i < count) : Ready i some (entry i 1) := by
  intro d mem
  have typed := HayateRustWordFlow.boundary top mem
  simp [mask,typed]

theorem from_entry (top : i < count) (mem : bb ∈ (methods i).blocks)
    (h : Ready i o (entry i (bb.number+1))) :
    Safe i bb.number bb.endOp 0 bb.statements o := by
  obtain ⟨ds,eq,subset⟩ := HayateRustWordFlow.block top mem
  exact ⟨ds,eq,fun d hd => h d (subset d hd)⟩

theorem commute :
    mask i (update (tags i) o op) = update (tags i) (mask i o) op := by
  funext n
  cases op with
  | visit | unwrap => rfl
  | invoke ref d how job =>
    by_cases same : n = d <;> simp [mask,update,HayateRustTagOrigins.write,same]
  | put d rhs =>
    by_cases same : n = d
    · cases rhs <;> simp [mask,update,HayateRustTagOrigins.write,same,
        HayateRustTagOrigins.source,HayateRustTagOrigins.read]
      split <;> rfl
    · simp [mask,update,HayateRustTagOrigins.write,same]

theorem step (h : Ready i o (before (tags i) op ds)) : Ready i (update (tags i) o op) ds := by
  rw [Ready,commute]
  exact HayateRustTagSafety.step h

theorem split (h : Safe i j term k (stmt :: xs) o) :
    ∃ ds, needed i j term (k+1) xs = some ds ∧ fresh stmt ds = true ∧
      Ready i o (extra i j k) ∧ Ready i o (before (tags i) stmt.interpret ds) := by
  obtain ⟨input,eq,full⟩ := h
  rw [needed] at eq
  cases rest : needed i j term (k+1) xs with
  | none => simp [rest] at eq
  | some ds =>
    have ok : fresh stmt ds = true := by
      apply Classical.byContradiction
      intro bad
      simp [rest,bad] at eq
    simp [rest,ok] at eq
    subst input
    exact ⟨ds,rfl,ok,fun d mem => full d (List.mem_append_left _ mem),
      fun d mem => full d (List.mem_append_right _ mem)⟩

theorem statement (h : Safe i j term k (stmt :: xs) o) :
    Safe i j term (k+1) xs (update (tags i) o stmt.interpret) := by
  obtain ⟨ds,eq,_,_,tail⟩ := split h
  exact ⟨ds,eq,step tail⟩

theorem expression_input (h : Safe i j term k (stmt :: xs) o)
    (atPos : expression i j k = some e) (mem : d ∈ reads e) (src : o d = some n) :
    n ∈ wordInputs i := by
  obtain ⟨_,_,_,ready,_⟩ := split h
  rw [extra,atPos] at ready
  exact origin ready mem src

/-- The source of a fresh slot can be any value, even a forbidden
    entry origin. This is because the slot is dead after StorageLive. -/
theorem storage (h : Safe i j term k (.live d :: xs) o) (value : Option Nat) :
    Safe i j term (k+1) xs (HayateRustTagOrigins.write o d value) := by
  obtain ⟨ds,eq,unread,_,tail⟩ := split h
  refine ⟨ds,eq,?_⟩
  intro q mem
  have ne : q ≠ d := fun same => by
    subst q
    simp [fresh,mem] at unread
  have valid := step tail q mem
  simpa [mask,Statement.interpret,update,HayateRustTagOrigins.write,ne] using valid

theorem end_ready (h : Safe i j term k [] o) : Ready i o (endReads i j term) := by
  obtain ⟨ds,eq,ready⟩ := h
  rw [needed] at eq
  exact Option.some.inj eq ▸ ready

theorem transfers (ops : List Instruction) (h : Ready i o (prior (tags i) ops ds)) :
    Ready i (ops.foldl (update (tags i)) o) ds := by
  induction ops generalizing o with
  | nil => exact h
  | cons op ops ih => exact ih (step (ds := prior (tags i) ops ds) (op := op) h)

theorem entered (top : i < count) (mem : bb ∈ (methods i).blocks)
    (h : Ready i o (entry i (bb.number+1))) :
    Ready i (bb.instructions.foldl (update (tags i)) o)
      (HayateRustWordFlow.exit i bb.number bb.endOp) := by
  have done : ∀ (k : Nat) (xs : List Statement) (p : Origin),
      Safe i bb.number bb.endOp k xs p →
        Ready i ((xs.map Statement.interpret).foldl (update (tags i)) p)
          (endReads i bb.number bb.endOp) := by
    intro k xs
    induction xs generalizing k with
    | nil => exact fun _ => end_ready
    | cons x xs ih => exact fun _ valid => ih _ _ (statement valid)
  have after := done 0 bb.statements o (from_entry top mem h)
  have eq : bb.instructions = bb.statements.map Statement.interpret ++ calls bb.endOp := by
    unfold Block.instructions
    cases bb.endOp <;> rfl
  rw [eq,List.foldl_append]
  exact transfers _ after

theorem successor (h : Ready i o (HayateRustWordFlow.exit i j term))
    (mem : pc ∈ successors term) : Ready i o (entry i pc) := by
  have full : Ready i o ((successors term).flatMap (entry i)) := by
    cases term with
    | bool | switchInt => exact (HayateRustTagSafety.observed.mp h).2
    | ret =>
      simp only [HayateRustWordFlow.exit] at h
      split at h
      · exact (HayateRustTagSafety.observed.mp h).2
      · exact h
    | assertOk =>
      simp only [HayateRustWordFlow.exit] at h
      split at h
      · exact fun q hq => h q (List.mem_cons_of_mem _ hq)
      · exact h
    | _ => exact h
  exact fun q hq => full q (List.mem_flatMap.mpr ⟨pc,mem,hq⟩)

/-- Reachability considers every ordinary successor, irrespective of
    budget, branch conditions and whether the path eventually accepts. -/
inductive Reach (i : Nat) : Nat → Origin → Prop
  | initial : Reach i 1 some
  | next {bb : Block} {p : Origin} {pc : Nat}
      (member : bb ∈ (methods i).blocks)
      (arrived : Reach i (bb.number+1) p)
      (dst : pc ∈ successors bb.endOp) :
    Reach i pc (bb.instructions.foldl (update (tags i)) p)

theorem Reach.ready (top : i < count) (h : Reach i pc o) : Ready i o (entry i pc) := by
  induction h with
  | initial => exact entry_words top
  | next member _ dst ih => exact successor (entered top member ih) dst

inductive AtStatement (i : Nat) (bb : Block) : Nat → List Statement → Origin → Prop
  | first {p : Origin} (atBlock : Reach i (bb.number+1) p) :
      AtStatement i bb 0 bb.statements p
  | next {k : Nat} {st : Statement} {ss : List Statement} {p : Origin}
      (prev : AtStatement i bb k (st :: ss) p) :
      AtStatement i bb (k+1) ss (update (tags i) p st.interpret)

theorem AtStatement.safe (top : i < count) (mem : bb ∈ (methods i).blocks)
    (atPos : AtStatement i bb k xs o) : Safe i bb.number bb.endOp k xs o := by
  induction atPos with
  | first atBlock => exact from_entry top mem (atBlock.ready top)
  | next _ ih => exact statement ih

theorem AtStatement.inputs (top : i < count) (mem : bb ∈ (methods i).blocks)
    (atPos : AtStatement i bb k (stmt :: xs) o)
    (eq : expression i bb.number k = some e) (read : d ∈ reads e) (src : o d = some n) :
    n ∈ wordInputs i :=
  expression_input (atPos.safe top mem) eq read src

theorem AtStatement.fresh_slot (top : i < count) (mem : bb ∈ (methods i).blocks)
    (atPos : AtStatement i bb k (.live d :: xs) o) :
    ∃ ds, needed i bb.number bb.endOp (k+1) xs = some ds ∧ d ∉ ds := by
  obtain ⟨ds,eq,unread,_⟩ := split (atPos.safe top mem)
  exact ⟨ds,eq,fun bad => by simp [fresh,bad] at unread⟩

theorem AtStatement.agrees (top : i < count) (mem : bb ∈ (methods i).blocks)
    (atPos : AtStatement i bb k (stmt :: xs) o)
    (eq : expression i bb.number k = some e)
    (r left right : Register) (args : ∀ n ∈ wordInputs i, left n = right n) :
    let a := HayateRustTagOrigins.replace left o r
    let b := HayateRustTagOrigins.replace right o r
    HayateRustWordEval.eval a e = HayateRustWordEval.eval b e ∧
      (HayateRustWordEval.defined a e ↔ HayateRustWordEval.defined b e) := by
  apply HayateRustWordEval.depends
  intro d read
  unfold HayateRustTagOrigins.replace
  cases src : o d with
  | none => rfl
  | some n => exact args n (atPos.inputs top mem eq read src)
end
end FormalProof4FHE.HasteBoots.HayateRustWordOrigins
