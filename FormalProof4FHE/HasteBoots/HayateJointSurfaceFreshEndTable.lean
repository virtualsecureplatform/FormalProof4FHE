module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndIndex

@[expose] public section
/-! Follow the shared shape, setup and table references at a batch extraction callback. -/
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
def layoutField (pack : Addr) (i : Nat) := pack.field (.tuple 3) i
def extractColumn (table : Addr) (i n : Nat) := Addr.element (table.field (.tuple 4) i) n
def proofValue (proof : Addr) (n : Nat) := (proof.element n).field (.adt 83 none) 1
def proofZero (proof : Addr) (n : Nat) := (proof.element n).field (.adt 83 none) 0

structure BatchLayout (pack cfg table : Addr) (sh : Datum) (mem : Heap) : Prop where
  outside : OuterRef pack
  shape : (layoutField pack 0).load mem = some sh
  setup : (layoutField pack 1).load mem = some (.pointer cfg none)
  data : (layoutField pack 2).load mem = some (.pointer table none)

theorem BatchLayout.saved (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (kept : SavedSlots keep mem after) : BatchLayout pack₀ cfg₀ tablePtr sh after :=
  ⟨layout.outside,(kept.load (a₀ := layoutField pack₀ 0) layout.outside).trans layout.shape,
    (kept.load (a₀ := layoutField pack₀ 1) layout.outside).trans layout.setup,
    (kept.load (a₀ := layoutField pack₀ 2) layout.outside).trans layout.data⟩

theorem outer_operand (ref : mem (.localSlot src) = .pointer ptr none)
    (outer : OuterRef ptr) (read : ptr.load mem = some v)
    (held : SavedSlots [src] mem after) (a b : Nat) :
    HayateRustUllbcHeap.read after (.deref (.slot src a) b) = some v := by
  simp only [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,Option.bind_eq_bind,
    Option.bind_some,show (Addr.root (.localSlot src)).load after = some (.pointer ptr none)
      by rw [Addr.load,held.slot_eq List.mem_cons_self,ref];rfl,Datum.target]
  exact (held.load outer).trans read

theorem BatchLayout.read_cfg
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (ops : Locals 79 11 mem after) (ref : mem (.localSlot 7) = .pointer (layoutField pack₀ 1) none) :
    after (.localSlot 27) = .pointer cfg₀ none := by
  apply copy_through (src := 7) (off := 7) (len := 1) (tmp := 78) (tmpTy := 65086)
    (bb := false) (place := .deref (.slot 7 65059) 110197) (v := .pointer cfg₀ none) ops rfl rfl
  · exact fun _ kept => outer_operand ref layout.outside layout.setup kept _ _
  exact fun _ => rfl

theorem BatchLayout.read_shape
    (layout : BatchLayout pack₀ cfg₀ tablePtr (factorShape num width nf terms) mem)
    (ops : Locals 79 11 mem after) (ref : mem (.localSlot 6) = .pointer (layoutField pack₀ 0) none) :
    after (.localSlot 28) = .bits width ∧ after (.localSlot 29) = .bits num := by
  have load (m : Heap) (held : SavedSlots [6] mem m) (k : Nat) :
      HayateRustUllbcHeap.read m (.field (.deref (.slot 6 30191) 7558) (.adt 153 none) k 533) =
        ((layoutField pack₀ 0).field (.adt 153 none) k).load m := by
    have active := (held.slot_eq List.mem_cons_self).trans ref
    simp only [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,Option.bind_eq_bind,
      Option.bind_some,show (Addr.root (.localSlot 6)).load m =
        some (.pointer (layoutField pack₀ 0) none) by rw [Addr.load,active];rfl,Datum.target]
    rfl
  constructor
  · apply copied_word (src := 6) (off := 10) (dstTy := 533)
      (place := .field (.deref (.slot 6 30191) 7558) (.adt 153 none) 1 533) ops rfl rfl
    intro m held
    rw [load _ held,Addr.load,(held.load (a₀ := layoutField pack₀ 0) layout.outside).trans layout.shape]
    rfl
  apply copied_word (src := 6) (off := 12) (dstTy := 533)
    (place := .field (.deref (.slot 6 30191) 7558) (.adt 153 none) 0 533) ops rfl rfl
  intro m held
  rw [load _ held,Addr.load,(held.load (a₀ := layoutField pack₀ 0) layout.outside).trans layout.shape]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
