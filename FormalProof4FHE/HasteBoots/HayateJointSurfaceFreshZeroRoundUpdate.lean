module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroRoundValues

@[expose] public section
/-! Transfer the evaluated vector into the next target and derive the challenge pair from the same sampled slice. -/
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
variable {lane : Nat} {evals : List Datum} {evalPtr expPtr : Addr}
open HayateRustUllbcHeap (address)
open HayateRustUllbcRvalue (borrow)
variable {arith : LaneOperations}
variable {inv : HayateRustUllbc.Invocation} {req : Request} {current updated : Heap}
    {index₀ : Nat} {question : List Datum} {result₀ : Datum}
variable {updateRound : RoundValues} {rounds query targets : List Datum} {roundPtr : Addr}
variable {rs : List (List Datum)} {u₀ : List Token} {pair₀ : Datum × Datum}
open HayateRustUllbcEval (tagOrBits)
variable {branchPC₀ badPC : Nat}
theorem RoundState.install
    (state : RoundState tr roundPtr width rs idx expected query mem)
    (coin : mem (.localSlot 38) = .vector sample)
    (next₀ : mem (.localSlot 44) = .vector targets)
    (calls : RoundCalls machine putLine compute updateRound) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 27 post stop (some 36) mem start) :
    ∃ mid m, SameSession start mid [] ∧ RoundState tr roundPtr width rs idx targets query m ∧
      m (.localSlot 38) = .vector sample ∧ m (.localSlot 57) = localView 38 sample ∧
      Resumes machine 27 post stop (some 39) m mid := by
  obtain ⟨old,ops,rest⟩ :=
    ran.discard_slot (k := 37) (d := 3) (ty := 1458) (dropId := 338) (unwind := 38) clean rfl
  let m₀ := replace old (.localSlot 3) .vacant
  have live : SavedSlots [1,2,4,6,9,38,44] mem m₀ :=
    (ops.kept (by decide +kernel)).write _ (by decide)
  have value₀ := (live.slot_eq (by decide)).trans next₀
  have wire : Wired 27 37 m₀ [localPointer 38] [1,2,4,6,9,38] := by
    rw [←overwrite value₀]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have claim : taken 27 37 m₀ (.localSlot 3) = .vector targets := by
    rw [←overwrite value₀]
    rfl
  obtain ⟨_,same,tail⟩ := rest.local_slice (d := 57) (fn := 73) (pc := some 39)
    calls.coins₀ (by decide +kernel) (fun _ => rfl) wire (by decide)
    ((live.slot_eq (by decide)).trans coin)
  have saved := (live.thin (other := [1,2,4,6,9,38]) (by simp)).trans
    (wire.saved.write (d := 57) (localView 38 sample) (by decide))
  exact ⟨_,_,same,⟨state.toRoundInput.kept (saved.thin (by simp)),claim,
    (saved.slot_eq (by decide)).trans state.points,(saved.slot_eq (by decide)).trans state.current⟩,
    (saved.slot_eq (by decide)).trans coin,root_eq ..,tail⟩

theorem round_pair_wire
    (slice : mem (.localSlot 57) = localView 38 sample) :
    Wired 27 39 mem [localView 38 sample] (38 :: roundKeep) := by
  have hit : runLocals 27 39 mem =
      some (replace (replace mem (.localSlot 56) (localView 38 sample)) (.localSlot 58) .vacant) := by
    change localSteps [Parents.reborrow 57 56 48849 1371 533 18536,.dead 58] mem = _
    rw [localSteps,borrow_run slice]
    rfl
  have eq := front_after hit
  constructor
  · rw [taken,eq]
    rfl
  rw [taken,eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem RoundCalls.pair_at
    (methods : RoundCalls machine putLine compute updateRound)
    (row : mem (.localSlot 38) = .vector sample)
    (slice : mem (.localSlot 57) = localView 38 sample)
    (ran : Resumes machine 27 post stop (some 39) mem start) :
    ∃ mid m z, compute sample = some z ∧ SameSession start mid [] ∧
      SavedSlots (38 :: roundKeep) mem m ∧ m (.localSlot 55) = pairResult z ∧
      Resumes machine 27 post stop (some 40) m mid := by
  obtain ⟨_,m,v,saved,read,same,_,tail⟩ :=
    ran.read (d := 55) (fn := 587) (pc := some 40) methods.pair (by decide +kernel)
      (fun _ => rfl) (round_pair_wire slice)
  have live : (Addr.root (.localSlot 38)).load m = some (.vector sample) := by
    rw [Addr.load,(saved.slot_eq (by decide)).trans row]
    rfl
  rw [pairMethod,localView,endView,vector_view live,Option.bind_some] at read
  obtain ⟨z,ok,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨_,_,_,ok,same,saved.write _ (by decide),rfl,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
