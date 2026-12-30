module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEvent
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcTraits
public import FormalProof4FHE.HasteBoots.HayateRustReturnValues

@[expose] public section
/-!
# Resolve calls by declaration number and monomorphized trait implementation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTargets

open HayateRustSource (sourceBody siteHooks count traitImplementation)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcProjection (Hook)
open HayateRustMir (SiteRef)
open HayateRustUllbcCall (Function Request prepare resolve)
open HayateRustUllbcHeap (Heap)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k u n decl : Nat} {bb : BasicBlock} {inv : Invocation} {fn : Target}
    {req : Request} {ref : SiteRef} {mem after : Heap}
/-- A compact inverse of the declaration numbers. Entries store
    the body index plus one. Both directions of lookup are checked. -/
def directory := (List.range count).foldl
  (fun t i => t ||| ((i+1) <<< (8 * (sourceBody i).decl))) 0

def index (decl : Nat) : Option Nat :=
  match (directory >>> (8 * decl)) &&& 255 with
  | 0 => none
  | i+1 => if i < count ∧ (sourceBody i).decl = decl then some i else none

theorem indexed (got : index decl = some i) : i < count ∧ (sourceBody i).decl = decl := by
  unfold index at got
  split at got
  · contradiction
  split at got <;> first | contradiction | cases got; assumption

set_option maxRecDepth 63000 in
set_option maxHeartbeats 90000000 in
theorem complete :
    (List.range count).all (fun i => index (sourceBody i).decl == some i) = true := by
  decide +kernel

theorem of_body (top : i < count) : index (sourceBody i).decl = some i :=
  beq_iff_eq.mp (List.all_eq_true.mp complete i (List.mem_range.mpr top))

theorem unique (first : i < count) (second : k < count)
    (eq : (sourceBody i).decl = (sourceBody k).decl) : i = k :=
  Option.some.inj ((of_body first).symm.trans ((congrArg index eq).trans (of_body second)))

def declaration (i j : Nat) : Target → Option Nat
  | .direct d _ => some d
  | .trait t m _ => traitImplementation (sourceBody i).decl j t m
  | .indirect _ => none

def route (i j : Nat) (fn : Target) := (declaration i j fn).bind index

theorem route_iff :
    route i j fn = some k ↔ k < count ∧ declaration i j fn = some (sourceBody k).decl := by
  constructor
  · intro h
    obtain ⟨d,got,pos⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨top,rfl⟩ := indexed pos
    exact ⟨top,got⟩
  · rintro ⟨top,got⟩
    rw [route,got,Option.bind_some,of_body top]

def implementation (i j : Nat) : Function → Option Nat
  | .direct d => index d
  | .trait t m => (traitImplementation (sourceBody i).decl j t m).bind index
  | .indirect _ => none

theorem resolved (i j : Nat) (ran : prepare mem inv = some (req,after)) :
    implementation i j req.func = route i j inv.func := by
  obtain ⟨_,_,cur,ok,_⟩ := HayateRustUllbcCall.prepared ran
  rcases req with ⟨call,fn,values⟩
  cases e : inv.func <;> rw [e,resolve] at ok <;> first | cases ok; rfl | skip
  obtain ⟨⟨value,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp ok
  cases value <;> first | contradiction | cases got; rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTargets
