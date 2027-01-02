module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshUniqueSites

@[expose] public section
/-! Resolve the incoming role call using the submitted API and the checked call graph. -/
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
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
theorem role_parent_of_call (origin : KeyOrigin lib entry packet total)
    (root : Reach lib pick entry i x mem xs ans y a)
    (frame : Frame lib fuel depth i x mem xs post ans y)
    (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (called : Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p))
    (link : (site i ref).target = .body k) (child : k ∈ roleChain) :
    roleParent entry.api k = some (i,p.number) := by
  have cases₀ := Parents.front_of_reach origin.seed origin.host.foreign origin.fixed root
  obtain ⟨ev,hit,recorded,_⟩ := valid.real frame.top link called
  have got := valid.called
  rw [hit] at got
  obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
  have coded := coherent frame.top valid.hit term
  obtain ⟨result,_,_,_⟩ := private_call coded call.prepared (reports coded recorded) link
  have target := (resolved i p.number call.prepared).symm.trans result
  have parent := Parents.permitted frame.top valid.hit term target
  have relay := relay_allowed frame.top valid.hit term target
  simp only [roleChain,List.mem_cons,List.not_mem_nil,or_false] at child
  rcases child with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Parents.allowed,relayAllowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at parent relay
  · exact False.elim (cases₀.firstDirect parent)
  · exact False.elim (cases₀.firstBatch parent)
  · exact False.elim (cases₀.firstWired parent)
  · rcases parent with h | h
    · rw [roleParent,(cases₀.wired h.1).1,h.1,h.2]; rfl
    exact False.elim (cases₀.firstPrefix h)
  · rw [parent.1,parent.2]; rfl
  · rw [parent.1,parent.2]; rfl
  · rw [parent.1,parent.2]; rfl
  · rw [parent.1,parent.2]; rfl
  · rw [relay.1,relay.2]; rfl
  · rcases parent with h | h
    · rw [roleParent,(cases₀.fused h.1).1,h.1,h.2]; rfl
    rcases (cases₀.prefixed h.1).1 with api | api <;> rw [roleParent,api,h.1,h.2] <;> rfl
  · rw [relay.1,relay.2]; rfl
  rw [parent.1,parent.2]; rfl

theorem role_parent_site (member : k ∈ roleChain)
    (parent : roleParent api k = some (i,j)) :
    i ∈ roleChain ∧ onceAt i j (roleBefore i) = true := by
  have cert : roleChain.all (fun k => (roleParent api k).all fun pair =>
      roleChain.contains pair.1 && roleSitesOnce.contains pair) = true := by
    cases api <;> decide +kernel
  have site := List.all_eq_true.mp cert k member
  simp only [parent,Option.all_some,Bool.and_eq_true,List.contains_iff_mem] at site
  exact ⟨site.1,List.all_eq_true.mp role_sites_once (i,j) site.2⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
