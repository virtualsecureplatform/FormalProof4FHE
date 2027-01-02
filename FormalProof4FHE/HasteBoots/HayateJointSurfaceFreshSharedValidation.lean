module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedEdges

@[expose] public section
/-! Trace the successful count test and protect both operands across nested validation loops. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}

def FoldSite.validation : FoldSite → List Nat
  | .fused =>
    [159,162,164,166,167,169,170,172,173,174,175,177,178,179,180,181,182,183,184,185,
     186,187,188,190,191,192,194,195,197,198,201,202,205,206,207,209,210,213,214,219,
     224,225,229,233,237,239,242,247]
  | .prefixed =>
    [183,186,188,190,191,193,194,196,197,198,199,201,202,203,204,205,206,207,208,209,
     210,211,212,214,215,216,218,219,221,222,225,226,229,230,231,233,234,237,238,243,
     248,249,253,257,261,263,266,271]
  | .key =>
    [184,188,191,194,197,201,204,208,211,215,221,227,229,230,231,232,233,234,235,236,
     237,238,239,241,242,243,245,246,248,249,252,253,256,257,258,260,261,264,265,270,
     275,276,280,284,288,290,293,298]

def FoldSite.saved (fs : FoldSite) := [fs.weightsSlot,fs.proofSlot]

def FoldSite.scratch (fs : FoldSite) (j : Nat) :=
  (if fs.main then Parents.outside fs.saved fs.parent j else reservedIn fs.parent fs.saved) &&
    plainBlock fs.saved fs.parent j

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 160000 in
theorem FoldSite.validates (fs : FoldSite) :
    tracedInterval fs.parent fs.success fs.vars fs.validation = true ∧
    checksZero fs.parent fs.compare fs.success (fs.checksSlot - 1) = true ∧
    (fs.success :: fs.validation).all fs.scratch = true := by
  cases fs <;> decide +kernel

theorem Occurs.previous_edge (seen : Occurs ps dst p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : uniqueFrom i back = true) (top : i < count)
    (nz : dst ≠ 0) (pos : back dst = some j) :
    ∃ q, Occurs ps j q ∧ OnEdge lib i j dst q.mem p.mem := by
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp seen.member
  obtain ⟨front,q,rfl,ok,step,heap,_⟩ := Loop.previous run eq (by rwa [seen.pc])
  rw [seen.pc] at step
  rw [List.append_assoc] at eq
  have num := Loop.uniqueFrom_source cert ok top step pos
  exact ⟨q,⟨List.mem_iff_append.mpr ⟨front,p::tail,eq⟩,num⟩,⟨⟨q,_,_,ok,num,step,rfl,heap⟩⟩⟩

theorem FoldSite.keep_validation (init : KeyOrigin lib entry packet k)
    (pc : j ∈ fs.success :: fs.validation) (step : Transition lib fs.parent j mem after)
    (used : d ∈ fs.saved) : after (.localSlot d) = mem (.localSlot d) := by
  have guard := List.all_eq_true.mp fs.validates.2.2 _ pc
  unfold FoldSite.scratch at guard
  obtain ⟨locations,simple⟩ := Bool.and_eq_true_iff.mp guard
  by_cases rot : fs.main = true
  · rw [ite_eq_left rot] at locations
    obtain ⟨static,empty⟩ := Bool.and_eq_true_iff.mp simple
    exact (shield_transition step (foreign_shield init.host.foreign locations)
      init.storage.clean (no_loans empty) static).slot used
  rw [ite_eq_right rot] at locations
  exact (init.storage.step locations step simple).slot used

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
