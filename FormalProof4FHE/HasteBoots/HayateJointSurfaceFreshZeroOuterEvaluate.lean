module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterViews

@[expose] public section
/-! Connect the public equality computation to all four borrowed operands and its exact return slot. -/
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
variable {checkRows : CheckRows} {hookPtr claimPtr : Addr} {shapeData : Datum} {rs₁ : List (List Datum)}
    {txPtr : Addr} {input₁ encoded result : Datum} {packed₁ : Addr} {claims : List Datum}
variable {outerOps : OuterOperations} {points₀ sum₀ : List Datum} {a₁₀ a₂₀ a₃₀ : Datum}
    {first₀ : List Datum} {eqRow : List Datum} {ℓ : Nat} {q₁ q₂ q₃ : Datum}
open Parents (atCell handle uninit freshBox boxTarget)
open HayateRustUllbcStore (store)
theorem EqualityInput.evaluate
    (args : EqualityInput points₀ mix pair query expected mem)
    (w : mem (.localSlot 77) = .bits width)
    (a : mem (.localSlot 78) = localView 26 points₀)
    (b : mem (.localSlot 82) = localView 30 mix)
    (c : mem (.localSlot 87) = endView queryField query)
    (calls : OuterCalls machine outerOps)
    (ran : Resumes machine 29 post stop (some 77) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ outerOps.equality width points₀ mix query = some v ∧
      EqualityInput points₀ mix pair query expected m ∧ m (.localSlot 76) = v ∧
      Resumes machine 29 post stop (some 78) m mid := by
  have first : front 29 77 mem = lastFront 29 77 0 mem := rfl
  have step₀ := front_step (i := 29) (j := 77) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 86) (a := 48880) (b := 20349) (c := 533) (e := 48879) c)
  have eq := first.trans step₀
  have wire : Wired 29 77 mem [.bits width,localView 26 points₀,localView 30 mix,
      endView queryField query] equalityKeep := by
    constructor <;> rw [taken,eq,←overwrite w,←overwrite a,←overwrite b]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,held,read,same,_,rest⟩ :=
    ran.read (d := 76) (fn := 1447) (pc := some 78) calls.equality (by decide +kernel)
      (fun _ => rfl) wire
  have left : (Addr.root (.localSlot 26)).load m = some (.vector points₀) := by
    rw [Addr.load,(held.slot_eq (by decide)).trans args.sampled];rfl
  have right : (Addr.root (.localSlot 30)).load m = some (.vector mix) := by
    rw [Addr.load,(held.slot_eq (by decide)).trans args.mixing];rfl
  have data := query_field ((held.slot_eq (by decide)).trans args.sub)
  simp only [publicEquality,localView,endView,vector_view left,vector_view right,
    vector_view data,Option.bind_eq_bind,Option.bind_some] at read
  exact ⟨_,_,v,same,read,args.kept (held.write (d := 76) v (by decide)),root_eq ..,rest⟩

theorem EqualityInput.evaluated
    (args : EqualityInput points₀ mix pair query expected mem)
    (config : ShapeRef tr ptr (factorShape num width nf terms) mem)
    (calls : OuterCalls machine outerOps)
    (ran : Resumes machine 29 post stop (some 67) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ outerOps.equality width points₀ mix query = some v ∧
      EqualityInput points₀ mix pair query expected m ∧ m (.localSlot 76) = v ∧
      Resumes machine 29 post stop (some 78) m mid := by
  obtain ⟨_,_,s₁,st,w,view,tail⟩ := args.points_view config calls ran
  obtain ⟨_,_,s₂,live,a,b,next⟩ := st.mix_view view calls tail
  have now := st.kept (live.thin (by simp))
  obtain ⟨_,_,s₃,held,c,d,more⟩ := now.query_view b calls next
  obtain ⟨_,_,_,s₄,read,new,out,rest⟩ := (now.kept (held.thin (by simp))).evaluate
    ((held.slot_eq (by decide)).trans ((live.slot_eq (by decide)).trans w))
    ((held.slot_eq (by decide)).trans a) c d calls more
  exact ⟨_,_,_,((s₁.silent s₂).silent s₃).silent s₄,read,new,out,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
