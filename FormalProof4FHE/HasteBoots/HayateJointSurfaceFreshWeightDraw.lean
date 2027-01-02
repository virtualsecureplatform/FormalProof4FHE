module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWeightRole

@[expose] public section
/-! Recover both exact challenge labels, the six prime tokens and the local copy of each challenge. -/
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
variable {weightsPtr checksPtr : Addr} {proofs weights : List Datum} {cnt : Nat}
variable {factors₀ : FoldFactors} {reads₀ : ZeroJudgment} {keyData gateData : Datum}
variable {gp : FoldParams}
variable {pw : PowerMethods} {main : Bool} {tau row₀ : Datum}
structure WeightState (num : Nat) (coins : List Datum) (idx : Nat)
    (rows : List Datum) (mem : Heap) : Prop where
  count : mem (.localSlot 2) = .bits num
  table : mem (.localSlot 5) = .vector rows
  size : mem (.localSlot 13) = .bits 6
  samples : mem (.localSlot 16) = .vector coins
  current : mem (.localSlot 28) = .bits idx

def weightKeep := [2,5,13,16,28]

theorem WeightState.kept
    (state : WeightState num coins idx rows mem) (live : SavedSlots weightKeep mem after) :
    WeightState num coins idx rows after :=
  ⟨(live.slot_eq (by decide)).trans state.count,(live.slot_eq (by decide)).trans state.table,
    (live.slot_eq (by decide)).trans state.size,(live.slot_eq (by decide)).trans state.samples,
    (live.slot_eq (by decide)).trans state.current⟩

theorem WeightInput.draw
    (args : WeightInput tr num main mem) (empty : mem (.localSlot 5) = .vector [])
    (size : mem (.localSlot 13) = .bits 6) (calls : WeightMethods machine pw)
    (ran : Resumes machine 43 post stop (some (tauSite main)) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.prime (foldLabel main) 6 ns) ∧
      ns.length = 6 ∧ WeightState num (primeCells ns) 0 [] m ∧
      Resumes machine 43 post stop (some 20) m mid := by
  have record : Records machine 43 (tauSite main) primeRecord := by
    cases main
    · exact calls.switching
    exact calls.rotation
  have wire : Wired 43 (tauSite main) mem
      [.pointer tr none,labelArg (tauSlot main) (foldLabel main),.bits 6] [2,5,13] := by
    rw [←overwrite args.transcript,←overwrite size]
    cases main <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot (tauSlot main))).load (taken 43 (tauSite main) mem) =
      some (.array (encode (foldLabel main))) := by
    rw [←overwrite args.transcript,←overwrite size]
    cases main <;> rfl
  obtain ⟨_,ns,clock,len,_,rest⟩ := ran.challenge (d := 16) (pc := some (tauNext main)) record
    (by cases main <;> decide +kernel) (by cases main <;> exact fun _ => rfl) wire name
  let m₀ := replace (taken 43 (tauSite main) mem) (.localSlot 16) (.vector (primeCells ns))
  obtain ⟨m₁,hold,more⟩ := rest.local_step (pc := some 19)
    (test := SavedSlots [2,5,13,16] m₀) (by
      intro _ _
      cases main <;> exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  obtain ⟨_,⟨save,idx⟩,out⟩ := more.local_step (pc := some 20)
    (test := fun m => SavedSlots [2,5,13,16] m₁ m ∧ m (.localSlot 28) = .bits 0) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  have live : SavedSlots [2,5,13] mem m₀ := wire.saved.write _ (by decide)
  have kept := hold.trans save
  have held := live.trans (kept.thin (by simp))
  exact ⟨_,_,_,clock,len,⟨(held.slot_eq (by decide)).trans args.count,
    (held.slot_eq (by decide)).trans empty,(held.slot_eq (by decide)).trans size,
    kept.slot_eq (by decide),idx⟩,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
