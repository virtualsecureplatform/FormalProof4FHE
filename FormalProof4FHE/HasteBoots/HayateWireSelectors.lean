module
public import FormalProof4FHE.HasteBoots.HayateFrameCheck
public import FormalProof4FHE.HasteBoots.HayateWired

@[expose] public section
/-!
# Causal selectors for a NAND program

A false tag names an input and a true tag names a gate. The three
vector lengths are fixed by the caller. Gate masks, program inputs
and public outputs each contain exactly 728 coefficients and a body.
The output selection may be empty or repeat a gate.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireSelectors

open NativeUsizeMessage (Usize)
open HayateStatementWords (C Cipher Key Inputs value)
open HayateFrameCheck (GateIO)
open HayateTransform (Pair)
open HayateWired (Submission)
open Protocol17PrefixAndVfheSecurity
  (CausalWireRef resolveCausalWire WiredPbsGate WiredPbsDag WiredStatement)
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

abbrev Ref := Bool × Usize

structure Program (i k o : ℕ) where
  inputs : Fin i → Cipher
  gates : Fin k → Ref × Ref
  indices : Fin o → Usize
  outputs : Fin o → Cipher

variable {i k o g : ℕ}

def legal (i g : ℕ) (a : Ref) := a.2.val < if a.1 then g else i

instance (i g : ℕ) (a : Ref) : Decidable (legal i g a) := by unfold legal; infer_instance

def causal (a : Ref) (h : legal i g a) : CausalWireRef i g :=
  if ht : a.1 = true then .gate a.2.val (by simpa only [legal,ht,ite_true] using h)
  else .input ⟨a.2.val,by simpa [legal,ht] using h⟩

def select (p : Program i k o) (wire : Fin k → Cipher) (j : Fin k) (a : Ref) : Option C :=
  if a.1 then
    if lt : a.2.val < j.val then some (value (wire ⟨_,lt.trans j.isLt⟩)) else none
  else
    if lt : a.2.val < i then some (value (p.inputs ⟨_,lt⟩)) else none

theorem present (p : Program i k o) (wire : Fin k → Cipher) (j : Fin k) (a : Ref) :
    (select p wire j a).isSome = true ↔ legal i j.val a := by
  simp only [select,legal]
  split <;> split <;> simp_all

theorem resolves (p : Program i k o) (wire : Fin k → Cipher) (j : Fin k) (a : Ref)
    (h : legal i j.val a) :
    select p wire j a = some (resolveCausalWire (value ∘ p.inputs) (value ∘ wire) j.isLt
      (causal a h)) := by
  by_cases b : a.1 = true
  · have lt : a.2.val < j.val := by simpa only [legal,b,ite_true] using h
    simp [select,b,lt,causal,resolveCausalWire]
  have lt : a.2.val < i := by simpa [legal,b] using h
  simp [select,b,lt,causal,resolveCausalWire]

namespace Program

variable (p : Program i k o)

def Valid :=
  0 < k ∧ (∀ j, legal i j.val (p.gates j).1 ∧ legal i j.val (p.gates j).2) ∧
    ∀ u, (p.indices u).val < k

instance : Decidable p.Valid := by unfold Valid; infer_instance

def check (wire : Fin k → Cipher) : Bool :=
  if h : p.Valid then
    decide (∀ u, value (p.outputs u) = value (wire ⟨_,h.2.2 u⟩))
  else false

def gate (h : p.Valid) (j : Fin k) : WiredPbsGate i j.val :=
  ⟨Prod.mk,causal _ (h.2.1 j).1,causal _ (h.2.1 j).2⟩

def dag (h : p.Valid) (key : Key) : WiredPbsDag i k o :=
  ⟨1,key,p.gate h,fun u => ⟨_,h.2.2 u⟩⟩

def submit (h : p.Valid) (key : Key) (wire : Fin k → Cipher) (handoff : Fin k → Pair) :
    Submission i k o :=
  ⟨⟨p.dag h key,value ∘ p.inputs⟩,value ∘ wire,handoff,value ∘ p.outputs⟩

def reference (wire : Fin k → Cipher) (g : Fin k) : Option GateIO := do
  let a ← select p wire g (p.gates g).1
  let b ← select p wire g (p.gates g).2
  return ((a,b),value (wire g))

theorem matched (key : Key) (wire : Fin k → Cipher) (handoff : Fin k → Pair) :
    p.check wire = true ↔ ∃ h : p.Valid, (p.submit h key wire handoff).matched := by
  unfold check
  split
  next h =>
    rw [decide_eq_true_eq]
    exact ⟨fun a => ⟨h,h.1.ne',a⟩,fun ⟨_,_,a⟩ => a⟩
  next h => simp [h]

theorem resolved (h : p.Valid) (key : Key) (wire : Fin k → Cipher) (handoff : Fin k → Pair)
    (g : Fin k) :
    let c := (p.submit h key wire handoff).batch
    p.reference wire g = some (c.statement.inputs g,c.outputs g) := by
  rw [reference,resolves _ _ _ _ (h.2.1 g).1,resolves _ _ _ _ (h.2.1 g).2]
  rfl

end Program
end FormalProof4FHE.HasteBoots.HayateWireSelectors
