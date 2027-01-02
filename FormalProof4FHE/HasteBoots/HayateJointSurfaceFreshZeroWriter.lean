module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroChild

@[expose] public section
/-! Isolate the transcript update performed by a nested helper. -/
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
variable {ns₀ : List Nat} {coins lines : List Datum} {nonce : Nat}
variable {ar : AtomicRows} {mode : Bool} {word : Nat}
variable {gas stack : Nat} {tx shape₀ proof : Addr} {xs₀ : List Datum}
    {inner outer : Heap} {core₀ : Datum} {ν : S}
theorem InnerCall.wired
    (inner₀ : InnerCall lib i j k d mem after x y ev inner)
    (wire : Wired i j mem xs keep) :
    ev.request.values = xs ∧ ev.taken = taken i j mem :=
  Prod.mk.inj (Option.some.inj (inner₀.sent.symm.trans wire.args_eq))

theorem InnerCall.stored
    (inner₀ : InnerCall lib i j k d mem after x y ev inner) :
    after (.localSlot d) = ev.answer.value := by
  rw [inner₀.placed,root_eq]

def Across (id : Nat) (keep : List Nat) (mem after : Heap) : Prop :=
  ∃ r, SavedSlots keep (replace mem (.allocation id) r) after

theorem InnerCall.writer
    (inner₀ : InnerCall lib i j k d mem after x y ev inner)
    (writes : paths k = [.arg 0])
    (receiver : ev.request.values[0]? = some (allocated id))
    (saved : SavedSlots keep mem ev.taken) (fresh : d ∉ keep) :
    Across id keep mem after := by
  obtain ⟨_,_,frame⟩ := inner₀.frame
  have updates := (reply_iff.mp frame.returned).2
  have effect := inner₀.changed
  rw [writes] at updates
  generalize ev.answer.changes = changes at updates effect
  cases updates with
  | cons head tail =>
    cases tail
    obtain ⟨a,v,_,_,rfl⟩ := head
    simp only [effects,List.foldlM_cons,HayateRustUllbcEffects.apply,HayateRustUllbcEffects.destination,
      HayateRustUllbcEffects.follow,receiver,allocated,Datum.present,Datum.target,
      Option.bind_eq_bind,Option.bind_some,HayateRustUllbcStore.store,List.foldlM_nil] at effect
    rw [inner₀.placed,←Option.some.inj effect]
    refine ⟨v,SavedSlots.write ?_ _ fresh⟩
    refine ⟨?_,?_,List.map_inj_left.mpr ?_⟩
    · intro d
      by_cases eq : d = id
      · subst d
        rw [root_eq,root_eq]
      rw [away (by simpa using eq),away (by simpa using eq),saved.allocations]
    · intro d
      exact saved.globals d
    intro d h
    exact saved.slot_eq h

theorem Across.slot_eq (held : Across id keep mem after) (live : d ∈ keep) :
    after (.localSlot d) = mem (.localSlot d) := by
  obtain ⟨_,save⟩ := held
  exact save.slot_eq live

theorem IsolatedRead.preserved
    (read : IsolatedRead id ptr v mem) (held : Across id keep mem after) :
    IsolatedRead id ptr v after := by
  obtain ⟨r,save⟩ := held
  exact ⟨(read.toOuterRead.away r read.separate).saved save,read.separate⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
