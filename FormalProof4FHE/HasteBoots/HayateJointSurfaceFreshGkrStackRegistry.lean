module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackSent

@[expose] public section
/-! Relate the stacked wrapper reply to the actual ordered opening registry. -/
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
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
def FoldSite.lookupPath (fs : FoldSite) :=
  fs.readValues :: (fs.remaining ++ [fs.assemble,fs.mapClaims,fs.branchClaims,fs.tagClaims])

theorem ProductSource.lookup_built (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (stored : InHeaderPacket packet (fs.gateTable entry.api) (.vector gateCols))
    (calls : AssemblyCalls lib fs build)
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.stackLookup p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 207 (.vector points))
    (checked : StagesRead lib pick entry fs reg) :
    RegisteredLookup build fs.main points gateCols reg := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,frame,check,exactly⟩ := checked
  cases role_path_unique src₀.init visit frame (by cases fs <;> decide)
  have run := visit.2.2.2
  obtain ⟨_,copy,held⟩ := src₀.preserves visit check fs.claims_region (by cases fs <;> rfl)
  obtain ⟨_,hit,path⟩ := copy.segment (src := fs.readValues) (pcs := fs.lookupPath)
    run fs.assembly_paths.1 visit.2.1.top (by cases fs <;> rfl)
  obtain ⟨ℓ,query,source,table⟩ := src₀.lookup_values stored visit seen event ret hit
  obtain ⟨_,trn,rest⟩ := path.uncons
  obtain ⟨_,extra,tail⟩ := rest.split
  obtain ⟨_,invoke,finish⟩ := tail.uncons
  have views := FoldSite.lookup_columns calls trn query source table
  obtain ⟨args,out,values,result,reply⟩ := (views.finish calls extra).sent calls invoke
  have done := FoldSite.claims_accepted (fs := fs)
    (finish.append (.cons (copy.move run) (.nil _))) (held.trans exactly) reply
  exact ⟨_,done ▸ result,values⟩

theorem ProductSource.stack_registry
    (src₀ : ProductSource lib pick entry (foldSite b entry.api.kind) packet k num width build₀)
    (stacked : entry.api.kind ≠ .direct16)
    (fields : ProjectedTables entry.api b packet gateCols matrix)
    (calls : AssemblyCalls lib (foldSite b entry.api.kind) build)
    (reply : RoleReply lib pick entry b entry.api.kind (okValue 207 (.vector points)))
    (checked : StagesRead lib pick entry (foldSite b entry.api.kind) reg) :
    RegisteredLookup build b points gateCols reg := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,seen,event,ret⟩ := reply
  have stored : InHeaderPacket packet ((foldSite b entry.api.kind).gateTable entry.api)
      (.vector gateCols) := by
    rw [FoldSite.stacked_table b entry.api stacked]
    exact fun ℓ m cell => (fields ℓ m cell).1.read
  have parent : role b entry.api.kind = (foldSite b entry.api.kind).parent := by
    cases b <;> cases h : entry.api.kind <;> first | rfl | contradiction
  have pc : lookupBlock b entry.api.kind = (foldSite b entry.api.kind).stackLookup := by
    cases b <;> cases h : entry.api.kind <;> first | rfl | contradiction
  rw [parent] at visit
  rw [pc] at seen
  have done := src₀.lookup_built stored calls visit seen event ret checked
  rw [show (foldSite b entry.api.kind).main = b by cases b <;> cases entry.api.kind <;> rfl] at done
  exact done

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
