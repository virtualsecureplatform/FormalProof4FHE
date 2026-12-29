module
public import FormalProof4FHE.HasteBoots.HayateRustBranches

@[expose] public section
/-!
# Definite initialization on normal verifier paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDefined

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {r t : Register} {d i bits rest : Nat} {v : Option Term}
    {op : Instruction} {D : Type} {xs : List (Tick D)}
/-- Bit `d` records that register `d` has an origin. At the Result
    return place this assertion is only needed on the successful tag. -/
def Has (m : Method) (r : Register) (f : Locals) (bits : Nat) :=
  ∀ d, bits.testBit d = true → (d = 0 → m.checked = true → r d = 0) → (f d).isSome = true

def active (bits : Nat) (result : Bool) (t : Term) :=
  (dependencies t).all fun d => bits.testBit d && (d != 0 || result)

def fromInputs (p : HayateRustAssignments.Program) :=
  p.inputs.foldr (fun d w => (2^d : Nat) ||| w) 0

theorem inputs (p : HayateRustAssignments.Program) :
    Has m r (start p) (fromInputs p) := by
  intro d bit _
  have mem : ∀ xs : List Nat,
      (xs.foldr (fun i w => (2^i : Nat) ||| w) 0).testBit d = true → d ∈ xs := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq,List.mem_cons]
      rintro (h|h)
      · exact .inl h.symm
      · exact .inr (ih h)
  simp [start,mem _ bit]

theorem restrict (has : Has m r f bits) (small : (rest &&& bits) = rest) : Has m r f rest := by
  intro i hi
  have test := congrArg (fun z : Nat => z.testBit i) small
  exact has i (by simpa only [Nat.testBit_and,hi,Bool.true_and] using test)

theorem initialized_at {result : Bool} {e : Term}
    (has : Has m r f bits) (read : active bits result e = true)
    (ok : result = true → m.checked = true → r 0 = 0) :
    initialized f e := by
  intro d hd
  obtain ⟨on,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp read d hd)
  apply has _ on
  rintro rfl
  exact ok (by simpa using good)

def marked (bits d : Nat) (value : Bool) :=
  if value then bits ||| 2^d else (bits ||| 2^d) ^^^ 2^d

theorem mark :
    (marked bits d b).testBit i = if i = d then b else bits.testBit i := by
  cases b <;> by_cases eq : i = d <;>
    simp [marked,Nat.testBit_or,Nat.testBit_xor,eq,Ne.symm]

def failure (m : Method) : Instruction → Bool
  | .put 0 (.tag 1) => m.checked
  | _ => false

def live (m : Method) (bits : Nat) (op : Instruction) (v : Option Term) :=
  match output op with
  | none => bits
  | some d => marked bits d (failure m op || v.any (active bits false))

theorem kept (h : Step op r xs t) (u : output op ≠ some i) : t i = r i := by
  cases h <;> try rfl
  all_goals
    simp only [output,ne_eq,Option.some.injEq] at u
    rw [HayateRustMir.set,ite_eq_right (Ne.symm u)]

theorem failed (h : Step op r xs t) (out : output op = some d) (reject : failure m op = true) :
    d = 0 ∧ m.checked = true ∧ t d = 1 := by
  cases op <;> try cases reject
  case put j kind =>
    cases j <;> cases kind <;> try cases reject
    rename_i n
    cases n with
    | zero => cases reject
    | succ n =>
      cases n
      case succ => cases reject
      simp only [output,Option.some.injEq] at out
      subst d
      cases h with
      | put _ _ _ _ ok =>
        exact ⟨rfl,reject,by rw [HayateRustMir.set,ite_eq_left rfl];exact ok⟩
theorem step (has : Has m r f bits) (h : Step op r xs t) :
    Has m t (update op v f) (live m bits op v) := by
  intro i marked ok
  unfold live at marked
  rw [update]
  cases out : output op with
  | none =>
    rw [out] at marked
    rw [kept h (by simp [out] : output op ≠ some i)] at ok
    exact has i marked ok
  | some d =>
    rw [out] at marked
    dsimp only at marked ⊢
    rw [mark] at marked
    by_cases eq : i = d
    · subst i
      rw [ite_eq_left rfl] at marked ⊢
      rcases Bool.or_eq_true_iff.mp marked with bad | available
      · obtain ⟨zero,checked,one⟩ := failed h out bad
        cases (ok zero checked).symm.trans one
      · cases v with
        | none => cases available
        | some term =>
          have valid := initialized_at has (e := term) (result := false)
            available (fun e => by cases e)
          simp only [Option.bind_some,expression,ite_eq_left valid,Option.isSome_some]
    · rw [ite_eq_right eq] at marked ⊢
      have ne : output op ≠ some i := by rw [out];exact fun e => eq (Option.some.inj e).symm
      rw [kept h ne] at ok
      exact has i marked ok
def needed (k : Partition) (pc bits : Nat) (returning : Bool) (t : Term) :=
  let skip := decide (k.split = .beep) && !k.allow pc true
  active bits returning (mask skip t)

theorem required {returning : Bool} {e : Term}
    (has : Has m r f bits) (read : needed k pc bits returning e = true)
    (selected : k.allow pc (k.split.active model a (fetch j)) = true)
    (ok : returning = true → m.checked = true → r 0 = 0) :
    initialized f (mask ((a.arg 6).tag != 0) e) := by
  have present := initialized_at has read ok
  by_cases skip : (decide (k.split = .beep) && !k.allow pc true) = true
  · rw [skip] at present
    obtain ⟨mode,none⟩ := Bool.and_eq_true_iff.mp skip
    have mute : ((a.arg 6).tag != 0) = true := by
      apply Classical.byContradiction
      intro no
      have on : k.split.active model a (fetch j) = true := by
        rw [of_decide_eq_true mode]
        simpa [Split.active,Split.key,Split.tag,eval] using no
      rw [on] at selected
      simp [selected] at none
    rwa [mute]
  rw [Bool.eq_false_iff.mpr skip] at present
  cases e <;> try exact present
  rename_i op term
  cases op <;> try exact present
  rw [mask]
  split
  · simp [initialized,dependencies]
  · exact present

def ready (p : HayateRustAssignments.Program) (k : Partition)
    (pc bits : Nat) (ret : Bool) (ref : SiteRef) :=
  (p.operands ref.point).all (needed k pc bits ret)

theorem reads {ret : Bool}
    (has : Has m r f bits) (read : ready p k pc bits ret ref = true)
    (selected : k.allow pc (k.split.active model a (fetch j)) = true)
    (ok : ret = true → m.checked = true → r 0 = 0) :
    ∀ t ∈ readArgs p a ref, initialized f t := by
  intro t mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  exact required has (List.all_eq_true.mp read _ he) selected ok
end
end FormalProof4FHE.HasteBoots.HayateRustDefined
