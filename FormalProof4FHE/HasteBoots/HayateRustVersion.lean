module
public import FormalProof4FHE.HasteBoots.HayateRustCreated

@[expose] public section
/-!
# Descriptor version transport through the release call sites
-/
namespace FormalProof4FHE.HasteBoots.HayateRustVersion

open HayateRustFlow HayateRustCalls HayateRustRun HayateRustAtFrame
open HayateRustSource HayateRustBootstrap
open HayateRustOrigin HayateRustEntry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {es : List (Line α S)} {model : Model α} {a : Call α}
    {i : Nat} {x y : S} {invoke : HayateRustOperands.Invoke α S}
/-- Number of field-zero projections from the first method argument
to the u32 descriptor version. A zero depth means this method never
constructs a transcript. -/
def depth (i : Nat) : Nat :=
  if i = trustedParent.id then 1
  else if callReadyDirect.id ≤ i ∧ i ≤ serveWired.id then 3
  else if entryPoint i then 2 else 0

def field : Nat → Value α → Value α
  | 0, v => v
  | d+1, v => field d (v.get 0)

def Version (d : Nat) (v : Value α) := d ≠ 0 → field d v = .word 5
abbrev Ready (i : Nat) (a : Call α) := Version (depth i) (a.arg 0)

theorem current (h : Ready i a) : Current i a := by
  intro e
  subst i
  exact h (by decide +kernel)

def getterCode (fn : Body) : Bool :=
  (match fn.sites 8 with
  | ⟨.foreign name,true,_,[[.arg 0]]⟩ => name == getter
  | _ => false) && fn.plan.any (fun stage => stage.must == [8])

def transfer (fn : Body) (d k : Nat) : List (List Expr) → Bool
  | [.arg 0 :: _] => k == d
  | [.field 0 (.arg 0) :: _] => d == k+1
  | [.ret 8 :: _] => d == 2 && k == 1 && getterCode fn
  | _ => false

def checkedSite (fn : Body) (d j : Nat) :=
  let s := fn.sites j
  match s.target with
  | .foreign _ => true
  | .body next => depth next == 0 || transfer fn d (depth next) s.operands

def safe (fn : Body) (d : Nat) :=
  fn.plan.all fun stage => (stage.loop ++ stage.must).all (checkedSite fn d)

set_option maxHeartbeats 42000000 in
set_option maxRecDepth 55000 in
private theorem finite : (List.range 183).all
    (fun i => safe (library i) (depth i)) = true := by decide +kernel

theorem covered (i : Nat) : safe (library i) (depth i) = true := by
  by_cases h : i < 183
  · exact List.all_eq_true.mp finite i (List.mem_range.mpr h)
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 183 := ⟨i - 183,by omega⟩
  have same : library (n + 183) = library 0 := rfl
  have set : depth (n + 183) = depth 0 := by
    unfold depth entryPoint callReadyDirect.id serveWired.id trustedParent.id
    have h : 175 ≤ n + 183 := by omega
    have hn : ¬ n + 183 ≤ 182 := by omega
    have ne : n + 183 ≠ 56 := by omega
    simp [h,hn,ne]
  rw [same,set]
  exact List.all_eq_true.mp finite 0 (by simp)
end
end FormalProof4FHE.HasteBoots.HayateRustVersion
