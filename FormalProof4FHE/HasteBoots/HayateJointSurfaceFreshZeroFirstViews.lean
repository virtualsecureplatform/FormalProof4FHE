module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroFirstBorrow

@[expose] public section
/-! Follow the mixing and sample borrows while retaining both slice lengths. -/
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
def rowKeep := [30,31,3,12,13,17]

theorem mixing_view
    (slice : mem (.localSlot 33) = localView 12 mix) :
    Wired 75 22 mem [localPointer 13] rowKeep ∧
      taken 75 22 mem (.localSlot 32) = localView 12 mix := by
  have start : front 75 22 mem = lastFront 75 22 0 mem := rfl
  have first := front_step (off := 0) (i := 75) (j := 22)
    (by intro b h; cases h; rfl)
    (borrow_run (dst := 32) (a := 18534) (b := 1371) (c := 533) (e := 18454) slice)
  have eq := start.trans first
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,eq]
  · rfl
  · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  rfl

theorem FirstInput.views
    (args : FirstInput id proof fst mem)
    (size : mem (.localSlot 4) = .bits width)
    (a : mem (.localSlot 12) = .vector mix)
    (b : mem (.localSlot 13) = .vector sample)
    (methods : FirstCalls machine alg compute)
    (ran : Resumes machine 75 post stop (some 18) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots claimKeep mem m ∧
      m (.localSlot 30) = .bits width ∧ m (.localSlot 31) = endView proof fst ∧
      m (.localSlot 32) = localView 12 mix ∧ m (.localSlot 37) = localView 13 sample ∧
      Resumes machine 75 post stop (some 25) m mid := by
  obtain ⟨_,ops⟩ := ran.locals
  obtain ⟨wire,w,f⟩ := args.claim_wire size ops
  obtain ⟨_,m,v,saved,read,same,rfl,tail⟩ :=
    ran.read (d := 33) (fn := 73) (pc := some 22) methods.mixing (by decide +kernel)
      (fun _ => rfl) wire
  rw [derefVec,localPointer,Loop.StdLib.sliceView,Addr.load,
    (saved.slot_eq (by decide)).trans a] at read
  have eq : localView 12 mix = v := Option.some.inj read
  subst v
  have held := saved.write (d := 33) (localView 12 mix) (by decide)
  obtain ⟨input,vec⟩ := mixing_view (mix := mix)
    (mem := replace _ (.localSlot 33) (localView 12 mix)) (root_eq (taken 75 18 mem) _ _)
  obtain ⟨_,m',v',live,read',clock,rfl,rest⟩ :=
    tail.read (d := 37) (fn := 73) (pc := some 25) methods.row (by decide +kernel)
      (fun _ => rfl) input
  have keep := held.trans (live.thin (by simp [claimKeep,rowKeep]))
  rw [derefVec,localPointer,Loop.StdLib.sliceView,Addr.load,
    (keep.slot_eq (by decide)).trans b] at read'
  have eq' : localView 13 sample = v' := Option.some.inj read'
  subst v'
  exact ⟨_,_,same.silent clock,keep.write (d := 37) (localView 13 sample) (by decide),
    (live.slot_eq (d := 30) (by decide)).trans w,(live.slot_eq (d := 31) (by decide)).trans f,vec,root_eq ..,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
