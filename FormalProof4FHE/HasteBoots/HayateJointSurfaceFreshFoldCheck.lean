module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFoldWeight

@[expose] public section
/-! Require the subclaim check on the same shape and the newly computed factor vector. -/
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
theorem FoldState.check_view
    (state : FoldState gp idx query mem) (row : mem (.localSlot 29) = .vector rows)
    (calls : FoldMethods machine factors₀ checks)
    (ran : Resumes machine 30 post stop (some 31) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (15 :: 29 :: foldKeep) mem m ∧
      m (.localSlot 44) = localPointer 15 ∧ m (.localSlot 45) = .pointer gp.shape none ∧
      m (.localSlot 47) = localView 29 rows ∧ Resumes machine 30 post stop (some 35) m mid := by
  have wire : Wired 30 31 mem [localPointer 29] (15 :: 29 :: foldKeep) := by
    rw [←overwrite state.shapeRef]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have args : taken 30 31 mem (.localSlot 44) = localPointer 15 ∧
      taken 30 31 mem (.localSlot 45) = .pointer gp.shape none := by
    rw [←overwrite state.shapeRef]; exact ⟨rfl,rfl⟩
  obtain ⟨_,same,rest⟩ := ran.local_slice (d := 47) (fn := 178) (pc := some 35)
    calls.rows (by decide +kernel) (fun _ => rfl) wire (by decide) row
  exact ⟨_,_,same,wire.saved.write (d := 47) (localView 29 rows) (by decide),
    args.1,args.2,root_eq ..,rest⟩

theorem FoldState.verify
    (st : FoldState gp idx query mem)
    (sub : mem (.localSlot 15) = subclaimCell qvs expected equality)
    (row : mem (.localSlot 29) = .vector rows)
    (a : mem (.localSlot 44) = localPointer 15)
    (b : mem (.localSlot 45) = .pointer gp.shape none)
    (c : mem (.localSlot 47) = localView 29 rows)
    (calls : FoldMethods machine factors₀ checks) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 30 post stop (some 35) mem start) (ok : passed 30 post) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (15 :: 29 :: foldKeep) mem m ∧
      checks.check (subclaimCell qvs expected equality) gp.layout (.vector rows) = some true ∧
      Resumes machine 30 post stop (some 41) m mid := by
  have first : front 30 35 mem = lastFront 30 35 0 mem := rfl
  have step₀ := front_step (i := 30) (j := 35) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 46) (a := 20249) (b := 11274) (c := 533) (e := 22147) c)
  have eq := first.trans step₀
  have wire : Wired 30 35 mem [localPointer 15,.pointer gp.shape none,localView 29 rows]
      (15 :: 29 :: foldKeep) := by
    constructor <;> rw [taken,eq,←overwrite a,←overwrite b]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,live,read,same,_,rest⟩ := ran.read (d := 43) (fn := 416) (pc := some 37)
    calls.verify (by decide +kernel) (fun _ => rfl) wire
  have good := fold_check_success clean rest ok
  rw [root_eq] at good
  have data := (st.layout.saved live).read
  have values : (Addr.root (.localSlot 29)).load m = some (.vector rows) := by
    rw [Addr.load,(live.slot_eq (by decide)).trans row]; rfl
  have sub₁ : (Addr.root (.localSlot 15)).load m = some (subclaimCell qvs expected equality) := by
    rw [Addr.load,(live.slot_eq (by decide)).trans sub]; rfl
  rw [EndChecks.verify,localPointer,borrowOne,sub₁,borrowOne,data,readVector,localView,
    endView,vector_view values] at read
  simp only [bind,pure,Option.bind_some,Option.map_some] at read
  cases hit : checks.check (subclaimCell qvs expected equality) gp.layout (.vector rows) with
  | none => rw [hit] at read; cases read
  | some value =>
    rw [hit] at read
    cases read
    cases value
    · contradiction
    obtain ⟨_,saved,out⟩ := fold_factor_branch (root_eq ..) rest
    exact ⟨_,_,same,(live.write _ (by decide)).trans saved,rfl,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
