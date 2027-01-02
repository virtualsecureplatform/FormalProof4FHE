module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroClaimWidth

@[expose] public section
/-! Resolve the shape and claim transcript labels against their respective borrows. -/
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
variable {alg : FirstOperations} {mix sample fst : List Datum} {pair : Datum × Datum}
    {z : Except Unit (Datum × Datum)} {lines₀ : List Datum}
variable {putLine : List Datum → Option Bytes} {claimRows : List Datum}
theorem ShapeRef.bind_shape
    (args : ShapeRef tr ptr sh mem)
    (methods : ShapeCalls machine batch)
    (ran : Resumes machine 85 post stop (some 4) mem start) :
    ∃ mid m bytes, SameSession start mid [.append reducedLabel bytes] ∧ batch.encode sh = some bytes ∧
      SavedSlots [1,3] mem m ∧ Resumes machine 85 post stop (some 8) m mid := by
  have wire : Wired 85 4 mem [.pointer tr none,labelArg 25 reducedLabel,.pointer ptr none] [1,3] := by
    rw [←overwrite args.tx,←overwrite args.ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 25)).load (taken 85 4 mem) =
      some (.array (encode reducedLabel)) := by
    rw [←overwrite args.tx,←overwrite args.ref]
    rfl
  obtain ⟨_,_,read,same,tail⟩ :=
    ran.append_read (d := 11) (fn := 2042) (pc := some 8) methods.packed (by decide +kernel)
      (fun _ => rfl) wire
  rw [labelArg,borrowed_bytes name (args.read.saved wire.saved).read] at read
  exact ⟨_,_,_,same,read,wire.saved.write _ (by decide),tail⟩

theorem FirstInput.bind_claim
    (args : FirstInput id proof xs mem)
    (tx₀ : mem (.localSlot 1) = .pointer tr none)
    (calls : BindCalls machine putLine)
    (ran : Resumes machine 85 post stop (some 8) mem start) :
    ∃ bytes, SameSession start stop [.append expectedLabel bytes] ∧ putLine xs = some bytes ∧
      post (.localSlot 0) = okValue 339 (.tuple []) := by
  have wire : Wired 85 8 mem [.pointer tr none,labelArg 27 expectedLabel,localPointer 3] [3] := by
    rw [←overwrite tx₀]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 27)).load (taken 85 8 mem) =
      some (.array (encode expectedLabel)) := by
    rw [←overwrite tx₀]
    rfl
  have view : (Addr.root (.localSlot 3)).load (taken 85 8 mem) = some (endView proof xs) := by
    rw [Addr.load,(wire.saved.slot_eq (by decide)).trans args.view]
    rfl
  obtain ⟨_,_,read,same,tail⟩ :=
    ran.append_read (d := 17) (fn := 2538) (pc := some 10) calls.claim (by decide +kernel)
      (fun _ => rfl) wire
  rw [appendSlice,labelArg,localPointer,borrowed_bytes name view,endView,
    vector_view (args.data.saved wire.saved).read,Option.bind_some] at read
  obtain ⟨out,rfl⟩ := tail.returns_value (v := okValue 339 (.tuple [])) rfl rfl
  exact ⟨_,same,read,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
