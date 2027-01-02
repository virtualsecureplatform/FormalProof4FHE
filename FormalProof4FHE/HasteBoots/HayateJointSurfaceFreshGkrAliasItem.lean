module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAliasUpdate

@[expose] public section
/-! Recover the enumerated index and follow the true mask branch for every used source. -/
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
set_option maxRecDepth 135000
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
open HayateRustUllbcHeap (Address)
variable {sources maskPtr cells : Addr} {roots : Nat → Digest} {grid : Nat → List Datum}
    {retained : List Nat} {key₀ : Digest}
variable {ops₁ : AliasOps} {early : Nat} {idx₀ : Option Nat} {before₀ : Heap}
open Loop.StdLib (iterator)
theorem alias_active
    (edge : OnEdge lib 72 15 dst mem after)
    (view : mem (.localSlot 2) = .pointer maskPtr (some n))
    (pos : mem (.localSlot 18) = .bits j)
    (active : ((maskPtr.slice n).element j).load mem = some (.bits 1)) : dst = 18 := by
  have hit : ∃ b, source 72 15 = some b := ⟨_,rfl⟩
  obtain ⟨bb,hit⟩ := hit
  have ok : localSteps bb.body mem = some (replace mem (.localSlot 17) (.bits 1)) := by
    have step : ∃ a, bb.body = [a] ∧
        MachineCode.step mem a = some (replace mem (.localSlot 17) (.bits 1)) := by
      have target : HayateRustUllbcHeap.read mem
          (.index (.deref (.slot 2 58023) 47202) (.copy 18 533) 1848) = some (.bits 1) := by
        simp only [HayateRustUllbcHeap.read,HayateRustUllbcHeap.address,Addr.load,
          HayateRustUllbcHeap.position,pos,view,Datum.target,Datum.present,Datum.bits?,
          Option.bind_eq_bind,Option.bind_some]
        exact active
      cases hit
      refine ⟨_,rfl,?_⟩
      simp only [MachineCode.step,MachineCode.evaluate,HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,target,
        Option.bind_eq_bind,Option.bind_some]
      rfl
    obtain ⟨a,eq,read⟩ := step
    rw [eq,localSteps,read]; rfl
  have branch := edge.plain rfl
  rw [plainStep,hit,Option.bind_eq_bind,Option.bind_some,ok] at branch
  cases hit
  exact (Option.some.inj (congrArg (Option.map Prod.fst) branch)).symm |> Option.some.inj

theorem AliasCursor.item (st : AliasCursor sources maskPtr cells n roots grid retained i mem)
    (methods : AliasMethods lib ops₁) (lt : j < n)
    (item : mem (.localSlot 11) = aliasItem sources j)
    (step : Transition lib 72 12 mem m₁) (edge : OnEdge lib 72 15 dst m₁ after) :
    dst = 18 ∧ AliasCursor sources maskPtr cells n roots grid retained i after ∧
      after (.localSlot 15) = .bits j ∧
      after (.localSlot 16) = .pointer (sources.element j) none := by
  obtain ⟨m,ops,save⟩ := ImportAt.exit (keep := 18 :: aliasLive) (no_call_import rfl)
    methods.clean step rfl
  have stable := (ops.kept (keep := aliasKeep) rfl).trans (save.thin (by decide))
  have now := st.kept stable (by decide)
  have a : m (.localSlot 15) = .bits j := by
    apply ops.extract (lo := 1) (len := 1) item rfl
    intro _ h; rw [←overwrite h]; rfl
  have b : m (.localSlot 16) = .pointer (sources.element j) none := by
    apply ops.extract (lo := 3) (len := 1) item rfl
    intro _ h; rw [←overwrite h]; rfl
  have c : m (.localSlot 18) = .bits j := by
    apply ops.extract (lo := 1) (len := 6) item rfl
    intro _ h; rw [←overwrite h]; rfl
  obtain ⟨_,view,used⟩ := now.mask
  have selected := alias_active edge view ((save.slot_eq (by decide)).trans c) (used j lt).2.read
  have held := quiet_saved (keep := aliasLive) edge.transition methods.clean rfl rfl
  exact ⟨selected,now.kept held (by decide),
    (held.slot_eq (by decide)).trans ((save.slot_eq (by decide)).trans a),
    (held.slot_eq (by decide)).trans ((save.slot_eq (by decide)).trans b)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
