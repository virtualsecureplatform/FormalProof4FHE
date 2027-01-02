module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroDrop

@[expose] public section
/-! The second validation reads precisely the result of the reduced_shape call. -/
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
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
open Parents (localPointer)
variable {checks : EndChecks} {sub₀ : Datum}
variable {cfg₀ ac₀ mask₀ proof₀ : Addr} {acc masks values terms : List Datum}
    {scalar nf : Nat}
open Parents (apart)
variable {pack₀ tablePtr tx₀ : Addr} {tmp tmpTy : Nat} {extra : Datum}
open HayateRustUllbcHeap (operand)
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (Callee)
variable {flag : Bool} {D : Type} {mark : D} {v₁ : Datum}
open Loop.Wiring (front)
variable {batch : ShapeOperations} {degree : Option Nat} {small : Datum}
    {labelPtr msg : Addr} {bytes : Bytes} {put : Datum → Option Bytes}
theorem reduced_degree
    (methods : ShapeCalls machine batch) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 73 post stop (some 17) mem start) (ok : passed 73 post)
    (stored : mem (.localSlot 20) = small) :
    ∃ mid m d, batch.validate small = some (some d) ∧
      SameSession start mid [] ∧ SavedSlots [1,2,3] mem m ∧
      Resumes machine 73 post stop (some 28) m mid := by
  have wire : Wired 73 17 mem [localPointer 20] [1,2,3,20] :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨mid,b,v,saved,check,same,_,tail⟩ :=
    ran.read (d := 18) (fn := 741) (pc := some 20) methods.lower rfl (fun _ => rfl) wire
  have cell := (saved.slot_eq (by decide)).trans stored
  simp only [ShapeOperations.degree,inspectShared,localPointer,borrowOne,Addr.load,cell,
    Option.bind_eq_bind] at check
  obtain ⟨s,read,degree⟩ := Option.bind_eq_some_iff.mp check
  cases HayateRustUllbcBranchReads.present read
  obtain ⟨de,eq,rfl⟩ := Option.map_eq_some_iff.mp degree
  obtain ⟨d,m,rfl,live,reply,rest⟩ := degree_passed true clean ok tail (root_eq ..)
  obtain ⟨m',through,left⟩ := rest.local_step (pc := some 25)
    (test := SavedSlots [1,2,3] m) (by
      intro _ _
      rw [←overwrite reply]
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  obtain ⟨_,held,after⟩ := left.discard_slot (k := 28) (d := 20) (ty := 7558)
    (dropId := 357) (unwind := 3) clean rfl
  refine ⟨_,_,_,eq,same,?_,after⟩
  exact ((saved.thin (by simp)).write _ (by decide)).trans
    (live.trans (through.trans ((held.kept (by decide +kernel)).write _ (by decide))))

theorem ShapeRef.reduced
    (args : ShapeRef tr ptr sh mem)
    (methods : ShapeCalls machine batch) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 73 post stop (some 12) mem start) (ok : passed 73 post) :
    ∃ mid m small d, batch.reduced sh = some small ∧ batch.validate small = some (some d) ∧
      SameSession start mid [] ∧ SavedSlots [1,2,3] mem m ∧
      Resumes machine 73 post stop (some 28) m mid := by
  have wire : Wired 73 12 mem [.pointer ptr none] [1,2,3] := by
    rw [←overwrite args.ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,small,eq,same,tail⟩ := ran.reduce_shape (d := 20) (pc := some 17) methods.reduced rfl
    (fun _ => rfl) wire (args.read.saved wire.saved).read
  obtain ⟨_,_,d,check,keep,saved,rest⟩ := reduced_degree methods clean tail ok (root_eq ..)
  exact ⟨_,_,small,d,eq,check,same.silent keep,(wire.saved.write _ (by decide)).trans saved,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
