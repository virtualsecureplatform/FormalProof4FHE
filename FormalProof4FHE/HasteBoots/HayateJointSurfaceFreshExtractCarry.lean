module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractSubclaim

@[expose] public section
/-! Identify the point or grid at the first builder call from the matching extraction return. -/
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
def directTail : List Nat := [202,206,210,215,218,220,221,222,224,228,231,233,236,240,244]

theorem direct_point (safe : Storage lib)
    (path : Walk lib 19 (extractTail true) mem after)
    (sent : mem (.localSlot 242) = okValue 336 (subclaimCell rows expected equality))
    (read : TerminalRead true after pts) : pts = .vector rows := by
  obtain ⟨m,stages,rest⟩ := Walk.split (pre := unwrapEnd true) (rest := directTail) path
  have hit := read_subclaim (solo := true) stages sent
  have held := safe.walk (keep := [239]) rfl rest (by decide +kernel)
  have cell : after (.localSlot 239) = subclaimCell rows expected equality :=
    (held.slot List.mem_cons_self).trans hit
  change outputRef.load after = some pts at read
  have known : outputRef.load after = some (.vector rows) := by rw [←overwrite cell]; rfl
  exact Option.some.inj (read.symm.trans known)

theorem batch_grid (safe : Storage lib)
    (path : Walk lib 20 (extractTail false) mem after)
    (sent : mem (.localSlot 431) = okValue 646 (.vector rows))
    (read : TerminalRead false after pts) : pts = .vector rows := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,path⟩ := path.uncons
  obtain ⟨m'',move,drop₀⟩ := path.uncons
  have result : m (.localSlot 430) = okValue 645 (.vector rows) := by
    apply branch.observed
    intro _ _ _
    rw [←overwrite sent]
    rfl
  have held := (quiet_saved (keep := [430]) tag safe.clean
    (by decide +kernel) (by decide +kernel)).slot_eq List.mem_cons_self
  have cell : m'' (.localSlot 429) = .vector rows := by
    apply move.observed
    intro _ _ _
    rw [←overwrite (held.trans result)]
    rfl
  have copied := quiet_saved (keep := [429]) drop₀.single safe.clean
    (by decide +kernel) (by decide +kernel)
  exact (show after (.localSlot 429) = pts from read).symm.trans
    ((copied.slot_eq List.mem_cons_self).trans cell)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
