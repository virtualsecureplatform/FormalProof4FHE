module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroOuterAllocate

@[expose] public section
/-! Prove that the ULLBC transmute and aggregate store initialize the same allocated singleton. -/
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
def queryPayload (pair : Datum × Datum) :=
  Datum.data 809 none [.tuple [],.data 813 none [.data 814 none [.array [matrixPair pair]]]]

def queryPlace : Place :=
  .field (.field (.field (.deref (.slot 118 48911) 48906) (.adt 809 none) 1 109453)
    (.adt 813 none) 0 109454) (.adt 814 none) 0 48905

def queryStore : HayateRustUllbc.Step :=
  .assign queryPlace (.aggregate (.array 7478 1) [.move (.slot 93 7478)])

theorem query_store
    (obj : mem (.allocation ℓ) = uninit 809 813 814)
    (ptr₀ : mem (.localSlot 118) = .pointer (atCell ℓ) none)
    (item : mem (.localSlot 93) = matrixPair pair) :
    step mem queryStore = some (replace (replace mem (.localSlot 93) .vacant)
      (.allocation ℓ) (queryPayload pair)) := by
  let m := replace mem (.localSlot 93) .vacant
  have live : m (.allocation ℓ) = uninit 809 813 814 := obj
  have put : store m (boxTarget ℓ 809 813 814) (.array [matrixPair pair]) =
      some (replace m (.allocation ℓ) (queryPayload pair)) := by
    simp only [boxTarget,atCell,store,Addr.load,live,uninit,Datum.fields,Datum.present,
      Option.bind_eq_bind,Option.bind_some,and_self,ite_true,List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    rfl
  change step mem queryStore = some (replace m _ _)
  rw [←put]
  unfold m
  rw [←overwrite ptr₀,←overwrite item]
  rfl

theorem initialized_query
    (box : mem (.localSlot 92) = handle 808 811 ℓ [] [])
    (obj : mem (.allocation ℓ) = uninit 809 813 814)
    (item : mem (.localSlot 29) = matrixPair pair) :
    ∃ m, front 29 80 mem = some ([handle 808 811 ℓ [] []],m) ∧
      m (.allocation ℓ) = queryPayload pair ∧ m (.localSlot 56) = mem (.localSlot 56) ∧
      m (.localSlot 76) = mem (.localSlot 76) := by
  have prefix₀ : ∃ m, front 29 80 mem = lastFront 29 80 4 m ∧
      SavedSlots [56,76,92] mem m ∧ m (.localSlot 118) = .pointer (atCell ℓ) none ∧
      m (.localSlot 93) = matrixPair pair := by
    rw [←overwrite box,←overwrite item]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨m,h,live,ptr₀,data⟩ := prefix₀
  have step₀ := front_step (i := 29) (j := 80) (off := 4)
    (by intro b hit; cases hit; rfl)
    (query_store ((live.allocations ℓ).trans obj) ptr₀ data)
  let filled := replace (replace m (.localSlot 93) .vacant) (.allocation ℓ) (queryPayload pair)
  have eq : front 29 80 mem = lastFront 29 80 5 filled := h.trans step₀
  have handle₀ : filled (.localSlot 92) = handle 808 811 ℓ [] [] :=
    (live.slot_eq (by decide)).trans box
  have value₀ : filled (.allocation ℓ) = queryPayload pair := root_eq ..
  have one : filled (.localSlot 56) = mem (.localSlot 56) := live.slot_eq (by decide)
  have two : filled (.localSlot 76) = mem (.localSlot 76) := live.slot_eq (by decide)
  rw [eq,←overwrite handle₀]
  rw [←overwrite handle₀] at value₀ one two
  exact ⟨_,rfl,value₀,one,two⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
