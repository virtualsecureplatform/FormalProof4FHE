module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroWidth

@[expose] public section
/-! Identify the physical equality draw and its borrowed result slice. -/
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
def equalityLabel := NativeTranscript.utf8 "packed zero atomic equality v4"
def localView (slot : Nat) (xs : List Datum) := endView (.root (.localSlot slot)) xs

theorem Resumes.local_view
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead derefVec))
    (sig : producer i j = some (d,fn)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [localPointer src] keep)
    (safe : src ∈ keep) (fresh : d ∉ keep)
    (row : mem (.localSlot src) = .vector xs) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots keep mem m ∧
      m (.localSlot d) = localView src xs ∧ Resumes machine i post stop pc m mid := by
  obtain ⟨_,_,v,live,read,same,_,rest⟩ := ran.read record sig next wire
  rw [derefVec,localPointer,Loop.StdLib.sliceView,Addr.load,(live.slot_eq safe).trans row] at read
  have eq : localView src xs = v := Option.some.inj read
  subst v
  exact ⟨_,_,same,live.write _ fresh,root_eq ..,rest⟩

theorem ShapeRef.equality_draw
    (args : ShapeRef tr ptr sh mem) (vars : mem (.localSlot 5) = .bits n)
    (count : mem (.localSlot 7) = .bits (width * n))
    (methods : EqualityCalls machine ar)
    (ran : Resumes machine 74 post stop (some 10) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.prime equalityLabel (width * n) ns) ∧
      ns.length = width * n ∧ width * n ≤ 548 ∧ ShapeRef tr ptr sh m ∧
      m (.localSlot 5) = .bits n ∧ m (.localSlot 13) = .vector (primeCells ns) ∧
      m (.localSlot 20) = localView 13 (primeCells ns) ∧
      Resumes machine 74 post stop (some 19) m mid := by
  have wire : Wired 74 10 mem [.pointer tr none,labelArg 44 equalityLabel,.bits (width * n)]
      [1,2,5] := by
    rw [←overwrite args.tx,←overwrite count]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have lab : (Addr.root (.localSlot 44)).load (taken 74 10 mem) =
      some (.array (encode equalityLabel)) := by
    rw [←overwrite args.tx,←overwrite count]
    rfl
  obtain ⟨_,ns,same,len,limit,next⟩ :=
    ran.challenge (d := 13) (pc := some 14) methods.draw (by decide +kernel) (fun _ => rfl) wire lab
  obtain ⟨_,_,clock,save,slice,tail⟩ :=
    next.local_view (src := 13) (d := 20) (fn := 73) (pc := some 19)
      (keep := [1,2,5,13]) (xs := primeCells ns) methods.view (by decide +kernel) (fun _ => rfl)
      ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩ (by decide) (by decide) rfl
  have live := (wire.saved.write (d := 13) (.vector (primeCells ns)) (by decide)).trans
    (save.thin (by simp))
  exact ⟨_,_,ns,same.silent clock,len,limit,args.kept (live.thin (by simp)),
    (live.slot_eq (by decide)).trans vars,save.slot_eq (by decide),slice,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
