module
public import FormalProof4FHE.HasteBoots.HayateRustFrameResults

@[expose] public section
/-!
# Compute the operands of a call from its Rust register bank
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMarshal

open HayateRustCells HayateRustCalls HayateRustAssignments HayateRustMir
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α}
open HayateRustInstructions (OperandRule general)
variable {g : OperandRule α}

abbrev Powers (α : Type) := Value α → Nat → Value α → Option (Value α)

def Respects (g : OperandRule α) (pow : Powers α) :=
  ∀ {p i v} (free : Value α), pow p i free = some v → g.generate p i v

abbrev Faithful (pow : Powers α) := Respects general pow

def head (v : Value α) : Value α → Value α
  | .fields xs => .fields (v :: xs.drop 1)
  | .variant t xs => .variant t (v :: xs.drop 1)
  | _ => .fields [v]

theorem first (v x : Value α) : (head v x).get 0 = v := by cases x <;> rfl

/-- Read an observed register. The environment supplies only erased
components. A return projection checks the caller's result place. -/
def load (pow : Powers α) (a : Call α) (free : Value α) : Cell α → Option (Value α)
  | .hole => some free
  | .generator p i => pow p i free
  | .firstOracle param =>
      if (free.get 0).get 0 = param then some free else some (head (head param (free.get 0)) free)
  | .result v => if a.out = v then some free else none
  | .zeroResult v => if a.arg 6 = .word 0 → a.out = v then some free else none
  | x => some x.value

def store (c : Call α) (i : Nat) (v : Value α) : Call α :=
  { c with arg := fun j => if j = i then v else c.arg j }

def fill (pow : Powers α) (a : Call α) : List (Cell α) → Nat → Call α → Option (Call α)
  | [],_,c => some c
  | x :: xs,i,c => do
    let v ← load pow a (c.arg i) x
    fill pow a xs (i+1) (store c i v)

variable {pow : Powers α} {x : Cell α} {xs : List (Cell α)}
    {i : Nat} {c d : Call α} {v : Value α}

theorem read_slot (hp : HayateRustMarshal.Respects g pow) (h : load pow a v x = some (d.arg i)) :
    g.accepts a d i x := by
  cases x <;> simp only [OperandRule.accepts,Cell.supplied,load,Option.some.injEq] at h ⊢
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact h.symm
  · exact hp v h
  · split at h
    · rw [← Option.some.inj h]; assumption
    · rw [← Option.some.inj h,first,first]
  · split at h
    · assumption
    · cases h
  · split at h
    · assumption
    · cases h

theorem filled (hp : HayateRustMarshal.Respects g pow) (h : fill pow a xs i c = some d) :
    (∀ j, j < i → d.arg j = c.arg j) ∧ g.reads a d i xs := by
  induction xs generalizing i c with
  | nil =>
    rw [fill] at h
    cases h
    exact ⟨fun _ _ => rfl,trivial⟩
  | cons x xs ih =>
    rw [fill] at h
    obtain ⟨v,loaded,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨early,ok⟩ := ih tail
    refine ⟨?_,read_slot (v := c.arg i) hp ?_,ok⟩
    · intro j lt
      rw [early j (by omega)]
      simp [store,Nat.ne_of_lt lt]
    · rw [early i (by omega),loaded]
      simp [store]
theorem return_fields (h : fill pow a xs i c = some d) :
    d.out = c.out ∧ d.info = c.info := by
  induction xs generalizing i c with
  | nil => rw [fill] at h; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [fill] at h
    obtain ⟨v,_,tail⟩ := Option.bind_eq_some_iff.mp h
    exact ih (c := store c i v) tail

def prepare (pow : Powers α) (p : HayateRustAssignments.Program)
    (model : Model α) (a : Call α) (bank : Bank α) (ref : SiteRef) :=
  fill pow a ((readArgs p a ref).map (compute model a bank (.fields []))) 0

theorem prepared {p : HayateRustAssignments.Program} {model : Model α} {ref : SiteRef}
    {bank : Bank α} (hp : HayateRustMarshal.Respects g pow) (h : prepare pow p model a bank ref c = some d) :
    g.reads a d 0 ((readArgs p a ref).map (compute model a bank (.fields []))) :=
  (filled hp h).2
end
end FormalProof4FHE.HasteBoots.HayateRustMarshal
