module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterPayload

@[expose] public section
/-! Read the initialized first point and append the exact query returned by the nested packed verifier. -/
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
def packedData (query expected : List Datum) :=
  Datum.data 804 none [.vector query,.vector expected]

theorem OuterCalls.singleton_query
    (calls : OuterCalls machine outerOps)
    (item : mem (.localSlot 29) = matrixPair pair)
    (ran : Resumes machine 29 post stop (some 78) mem start) :
    ∃ mid m, SameSession start mid [] ∧ m (.localSlot 90) = .vector [matrixPair pair] ∧
      m (.localSlot 56) = mem (.localSlot 56) ∧ m (.localSlot 76) = mem (.localSlot 76) ∧
      Resumes machine 29 post stop (some 82) m mid := by
  obtain ⟨_,_,ℓ,clock,box,obj,one,two,three,tail⟩ := calls.allocated_query ran
  obtain ⟨m,front₀,live,left,right⟩ := initialized_query box obj (one.trans item)
  obtain ⟨_,_,read,same,rest⟩ :=
    tail.observe (d := 90) (fn := 1449) (pc := some 82) calls.into (by decide +kernel)
      (fun _ => rfl) front₀
  have obj : (atCell ℓ).load m = some (queryPayload pair) := by
    rw [atCell,Addr.load,live];rfl
  have data : (boxTarget ℓ 809 813 814).load m = some (.array [matrixPair pair]) := by
    rw [boxTarget,Addr.load,Addr.load,Addr.load,obj]
    rfl
  have only : unboxQuery m [handle 808 811 ℓ [] []] = some (.vector [matrixPair pair]) := by
    change (do
      let .array [p] ← (boxTarget ℓ 809 813 814).load m | none
      return Datum.vector [p]) = _
    rw [data]
    rfl
  rw [only] at read
  cases read
  exact ⟨_,_,clock.silent same,root_eq ..,left.trans two,right.trans three,rest⟩

def partialQuery (expected : List Datum) := Datum.data 804 none [.vacant,.vector expected]

theorem OuterCalls.extend_query
    (calls : OuterCalls machine outerOps)
    (head₀ : mem (.localSlot 90) = .vector [matrixPair pair])
    (sub : mem (.localSlot 56) = packedData query expected)
    (ran : Resumes machine 29 post stop (some 82) mem start) :
    ∃ mid m, SameSession start mid [] ∧
      m (.localSlot 90) = .vector (matrixPair pair :: query) ∧
      m (.localSlot 56) = partialQuery expected ∧ m (.localSlot 76) = mem (.localSlot 76) ∧
      Resumes machine 29 post stop (some 84) m mid := by
  have wire : Wired 29 82 mem [localPointer 90,.vector query] [76,90] := by
    rw [←overwrite sub]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have split : taken 29 82 mem (.localSlot 56) = partialQuery expected := by
    rw [←overwrite sub]
    rfl
  obtain ⟨mid,m,q,r,_,out,saved,sent,⟨read,rfl⟩,changed,issued,closed,pos,tail⟩ :=
    ran.record (d := 94) (fn := 1450) (pc := some 84) calls.extend (by decide +kernel)
      (fun _ => rfl) wire
  have current := (saved.slot_eq (by decide)).trans head₀
  rw [sent,localPointer,extendQuery,Addr.load,current] at read
  have result : (⟨.tuple [],[.update (.arg 0) (.vector (matrixPair pair :: query))]⟩ : Reply) =
      r := Option.some.inj read
  subst r
  have wrote : replace m (.localSlot 90) (.vector (matrixPair pair :: query)) = out :=
    Option.some.inj changed
  subst out
  rw [←pos] at split
  let new := replace (replace m (.localSlot 90) (.vector (matrixPair pair :: query)))
    (.localSlot 94) (.tuple [])
  exact ⟨_,new,⟨issued,closed⟩,rfl,split,saved.slot_eq (by decide),tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
