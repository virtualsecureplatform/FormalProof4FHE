module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWeightStore

@[expose] public section
/-! Split the Rust degree-six weight generator at its unsigned gate-count comparison. -/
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
structure WeightInput (tr : Addr) (num : Nat) (main : Bool) (mem : Heap) : Prop where
  transcript : mem (.localSlot 1) = .pointer tr none
  count : mem (.localSlot 2) = .bits num
  degree : mem (.localSlot 3) = .bits 6
  role : mem (.localSlot 4) = .bits main.toNat

theorem WeightInput.kept
    (args : WeightInput tr num main mem) (held : SavedSlots [1,2,3,4] mem after) :
    WeightInput tr num main after :=
  ⟨(held.slot_eq (by decide)).trans args.transcript,(held.slot_eq (by decide)).trans args.count,
   (held.slot_eq (by decide)).trans args.degree,(held.slot_eq (by decide)).trans args.role⟩

def leWord (n m : Nat) :=
  (HayateRustWordEval.flag (decide ((BitVec.ofNat 64 n).toNat ≤ (BitVec.ofNat 64 m).toNat))).toNat

theorem WeightInput.guard
    (args : WeightInput tr num main mem) (fit : num < 2^64)
    (ran : Resumes lib 43 post y (some 2) mem x) :
    ∃ m, SavedSlots [1,2,3,4,5] mem m ∧
      Resumes lib 43 post y (some (if num ≤ 1 then 3 else 4)) m x := by
  apply ran.local_exit (check := fun m => SavedSlots [1,2,3,4,5] mem m ∧
    m (.localSlot 6) = .bits (leWord num 1)) rfl
  · rw [←overwrite args.count]
    exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩
  rintro m ⟨keep,bit⟩
  simp only [leWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (show 1 < 2^64 by decide)] at bit
  suffices ∃ m', runExit lib 43 2 m =
      some (some (if num ≤ 1 then 3 else 4),m') ∧ SavedSlots [1,2,3,4,5] m m' by
    obtain ⟨_,hit,save⟩ := this
    exact ⟨_,hit,keep.trans save⟩
  rw [←overwrite bit]
  by_cases le : num ≤ 1
  · rw [ite_eq_left le,decide_eq_true le]
    exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  rw [ite_eq_right le,decide_eq_false le]
  exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

theorem WeightInput.initialize
    (args : WeightInput tr num main mem) (fit : num < 2^64)
    (calls : WeightMethods machine pw)
    (ran : Resumes machine 43 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ WeightInput tr num main m ∧
      m (.localSlot 5) = .vector [] ∧
      Resumes machine 43 post stop (some (if num ≤ 1 then 3 else 4)) m mid := by
  have wire : Wired 43 0 mem [] [1,2,3,4] :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,v,held,read,clock,_,rest⟩ :=
    ran.read (d := 5) (fn := 483) (pc := some 2) calls.empty (by decide +kernel)
      (fun _ => rfl) wire
  have eq : Datum.vector [] = v := Option.some.inj read
  subst v
  have st := args.kept (held.write (d := 5) (.vector []) (by decide))
  obtain ⟨_,live,more⟩ := st.guard fit rest
  exact ⟨_,_,clock,st.kept (live.thin (by simp)),live.slot_eq (by decide),more⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
