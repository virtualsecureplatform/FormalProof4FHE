module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroLaneSum

@[expose] public section
/-! Identify the borrowed sum and expected entry consumed by the equality call. -/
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
theorem expected_wire
    (ref : mem (.localSlot 3) = endView expPtr expected)
    (pos : mem (.localSlot 23) = .bits lane)
    (sum₀ : mem (.localSlot 9) = localPointer 10) :
    Wired 28 11 mem [localPointer 10,.pointer (sliceEntry expPtr expected lane) none]
      (10 :: laneKeep) := by
  have first : front 28 11 mem = lastFront 28 11 0 mem := rfl
  have step₀ := front_step (off := 0) (i := 28) (j := 11)
    (by intro block hit; cases hit; rfl)
    (entry_borrow (dst := 22) (srcTy := 18215) (sliceTy := 1371) (elemTy := 457)
      (md := 603) (dstTy := 55572) ref pos)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite sum₀]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem expected_compared
    (read : arith.compare m [localPointer 10,.pointer (sliceEntry expPtr expected lane) none] =
      some v)
    (data : expPtr.load m = some (.vector expected)) :
    ∃ c b, expected[lane]? = some c ∧ arith.equal (m (.localSlot 10)) c = some b ∧
      v = .bits b.toNat := by
  simp only [LaneOperations.compare,localPointer,borrowOne,Addr.load.eq_1,Option.bind_eq_bind] at read
  obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨c,second,tail⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,compare,finish⟩ := Option.bind_eq_some_iff.mp tail
  exact ⟨c,b,(entry_observed data second).1,by rw [HayateRustUllbcBranchReads.present first]; exact compare,
    (Option.some.inj finish).symm⟩

theorem LaneState.compare
    (args : LaneState width evalPtr expPtr evals expected lane mem)
    (pos : mem (.localSlot 23) = .bits lane)
    (sum₀ : mem (.localSlot 9) = localPointer 10)
    (calls : LaneCalls machine arith)
    (ran : Resumes machine 28 post stop (some 11) mem start) :
    ∃ mid m c b, SameSession start mid [] ∧ LaneState width evalPtr expPtr evals expected lane m ∧
      expected[lane]? = some c ∧ arith.equal (mem (.localSlot 10)) c = some b ∧
      m (.localSlot 8) = .bits b.toNat ∧ Resumes machine 28 post stop (some 13) m mid := by
  obtain ⟨_,_,v,held,read,same,_,tail⟩ :=
    ran.read (d := 8) (fn := 1178) (pc := some 13) calls.compare (by decide +kernel)
      (fun _ => rfl) (expected_wire args.claimed pos sum₀)
  obtain ⟨c,b,entry₀,equal,rfl⟩ := expected_compared read (args.target.saved held).read
  rw [held.slot_eq List.mem_cons_self] at equal
  exact ⟨_,_,c,b,same,args.kept ((held.thin (by simp)).write (d := 8)
    (.bits b.toNat) (by decide)),entry₀,equal,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
