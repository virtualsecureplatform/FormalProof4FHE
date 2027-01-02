module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRowsWire

@[expose] public section
/-! Identify the Rust slice supplied to each coin_row invocation. -/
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
theorem Resumes.coin_row
    (ran : Resumes machine 84 post stop (some j) mem start)
    (record : Records machine 84 j (quietRead (rowMethod ar.split)))
    (sig : producer 84 j = some (d,2584)) (next : ∀ m, nextBlock machine 84 j m = some pc)
    (wire : Wired 84 j mem [localView 18 xs,.bits n,.bits width] keep)
    (safe : 18 ∈ keep) (fresh : d ∉ keep)
    (row : mem (.localSlot 18) = .vector xs) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots keep mem m ∧
      ar.split xs n width = some (m (.localSlot d)) ∧ Resumes machine 84 post stop pc m mid := by
  obtain ⟨_,m,v,live,read,same,_,rest⟩ := ran.read record sig next wire
  have e := read_vector (ptr := .root (.localSlot 18)) (mem := m) (rows := xs)
    (by rw [Addr.load,(live.slot_eq safe).trans row]; rfl)
  unfold readVector at e
  obtain ⟨_,borrowed,out⟩ := Option.map_eq_some_iff.mp e
  cases Datum.vector.inj out
  refine ⟨_,_,same,live.write _ fresh,?_,rest⟩
  rw [root_eq]
  simpa only [rowMethod,localView,endView,borrowed,Option.bind_eq_bind,Option.bind_some] using read

theorem CoinCalls.matrix
    (methods : CoinCalls machine ar)
    (row : mem (.localSlot 18) = .vector xs)
    (num₀ : mem (.localSlot 6) = .bits n)
    (ran : Resumes machine 84 post stop (some 33) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots [2,6,18] mem m ∧
      ar.split xs 0 n = some (m (.localSlot 30)) ∧
      Resumes machine 84 post stop (some 37) m mid := by
  obtain ⟨_,_,same,keep,slice,tail⟩ :=
    ran.local_view (src := 18) (d := 32) (fn := 73) (pc := some 35)
      (keep := [2,6,18]) methods.first (by decide +kernel) (fun _ => rfl)
      ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩ (by decide) (by decide) row
  obtain ⟨_,_,clock,live,split,rest⟩ :=
    tail.coin_row (d := 30) (pc := some 37) methods.mixing (by decide +kernel) (fun _ => rfl)
      (mixing_wire slice ((keep.slot_eq (by decide)).trans num₀)) (by decide) (by decide)
      ((keep.slot_eq (by decide)).trans row)
  exact ⟨_,_,same.silent clock,keep.trans live,split,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
