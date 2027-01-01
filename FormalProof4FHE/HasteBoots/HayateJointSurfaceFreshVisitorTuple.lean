module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorEdges
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorCleanup

@[expose] public section
/-! The actual closure argument tuple starts with the index computed by the loop. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
theorem Visitor.index_copy (hit : source g.method 4 = some bb)
    (run : localSteps (bb.body.take 17) mem = some mid)
    (index : RegisterWord mem 7 n) :
    mid (.localSlot 18) = .bits n := by
  have code (m : Heap) (eq : m (.localSlot 7) = .bits n) :
      readPart g.method 4 12 1 18 m = some (.bits n) := by
    rw [←overwrite eq]
    cases g <;> rfl
  have safe : (source g.method 4).any (fun b =>
      ((b.body.take 17).take 12).all (operation [7]) &&
      (((b.body.take 17).drop 12).drop 1).all (operation [18])) = true := by
    cases g <;> decide +kernel
  simp only [hit,Option.any_some,Bool.and_eq_true] at safe
  have select : (source g.method 4).map (fun b => ((b.body.take 17).drop 12).take 1) =
      (source g.method 4).map (fun b => (b.body.drop 12).take 1) := by cases g <;> rfl
  rw [hit,Option.map_some,Option.map_some,Option.some.injEq] at select
  obtain ⟨before,first,rest⟩ := Loop.Wiring.Scratch.splitSteps (n := 12) run
  obtain ⟨last,copy,finish⟩ := Loop.Wiring.Scratch.splitSteps (n := 1) rest
  specialize code before (((locals_kept first safe.1).slot_eq List.mem_cons_self).trans index.1)
  rw [select] at copy
  simp only [readPart,hit,Option.bind_eq_bind,Option.bind_some,copy,pure,Option.some.injEq] at code
  exact ((locals_kept finish safe.2).slot_eq List.mem_cons_self).trans code

def Visitor.pack : HayateRustUllbc.Step :=
  .assign (.slot 17 0) (.aggregate .tuple
    [.move (.slot 18 0),.move (.slot 19 0),.move (.slot 20 0)])

theorem Visitor.pack_step (run : localSteps [pack] mem = some mid)
    (index : mem (.localSlot 18) = .bits n) :
    ∃ a b, mid (.localSlot 17) = .tuple [.bits n,a,b] := by
  rw [localSteps] at run
  obtain ⟨m,assigned,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  rw [pack,step] at assigned
  obtain ⟨⟨v,t⟩,tuple,write⟩ := Option.bind_eq_some_iff.mp assigned
  rw [evaluate] at tuple
  obtain ⟨⟨args,endMem⟩,got,formed⟩ := Option.bind_eq_some_iff.mp tuple
  rw [takeAll] at got
  obtain ⟨⟨i,m₁⟩,a,got⟩ := Option.bind_eq_some_iff.mp got
  have read := HayateRustUllbcMove.original a
  change (mem (.localSlot 18)).present = some i at read
  rw [index] at read
  cases read
  obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  rw [takeAll] at got
  obtain ⟨⟨a,m₂⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨_,_⟩,got,eq⟩ := Option.bind_eq_some_iff.mp got
  cases eq
  rw [takeAll] at got
  obtain ⟨⟨b,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp got
  cases got
  cases formed
  cases write
  exact ⟨a,b,rfl⟩

theorem Visitor.index_arg (ops : FixedArgs g.method 4 mem mid xs)
    (index : RegisterWord mem 7 n) : ∃ a b, xs[1]? = some (.tuple [.bits n,a,b]) := by
  rw [ops.moved 1 17 (by cases g <;> rfl)]
  obtain ⟨b,hit,run⟩ := ops.ops
  obtain ⟨last,pre,op⟩ := Loop.Wiring.Scratch.splitSteps (n := 17) run
  have copy := index_copy hit pre index
  have packEq : (source g.method 4).bind (fun r => localSteps (r.body.drop 17) last) =
      localSteps [pack] last := by cases g <;> rfl
  rw [hit,Option.bind_some,op] at packEq
  obtain ⟨a,b,eq⟩ := pack_step packEq.symm copy
  exact ⟨_,_,congrArg some eq⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
