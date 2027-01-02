module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectContext

@[expose] public section
/-! Read num_vars and width from the actual product profile and retain the transcript receiver. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
structure DirectProductMethods (lib : Imports S) (b : Bool) (build : ProductBuilder) : Prop where
  params : ReadOnlyAt lib (role b .direct16) (directVars b) (profileReader 0)
  width : b = false → ReadOnlyAt lib 19 148 (profileReader 1)
  shape : ReadOnlyAt lib (role b .direct16) (directBuild b) (productCall build)
  view : ReadOnlyAt lib (role b .direct16) (directView b) derefVec

def directBaseSlots (b : Bool) :=
  [1,(productSite b).paramSlot,directDigitSlot b,directData b,39]

def directVarSlot (b : Bool) := if b then 170 else 192
def directWidthSlot (b : Bool) := if b then 39 else 194

theorem DirectContext.kept (st : DirectContext b api ptr ℓ id num width z mem)
    (saved : SavedSlots (directBaseSlots b) mem after) :
    DirectContext b api ptr ℓ id num width z after :=
  ⟨st.profile.kept saved (by simp [directBaseSlots]),
    fun h => (saved.slot_eq (by simp [directBaseSlots])).trans (st.columns h),
    (saved.slot_eq (by simp [directBaseSlots])).trans st.digits,
    (saved.slot_eq (by simp [directBaseSlots])).trans st.reference,
    (saved.load (directAddr_outer b api ℓ)).trans st.proof,
    fun h => (saved.slot_eq List.mem_cons_self).trans (st.transcript h),st.separate⟩

structure DirectWords (b : Bool) (api : Surface) (ptr : Addr) (ℓ id num width : Nat)
    (z : Datum) (mem : Heap) : Prop extends DirectContext b api ptr ℓ id num width z mem where
  tx : mem (.localSlot (directTx b)) = directReceiver b id
  vars : mem (.localSlot (directVarSlot b)) = .bits num

theorem DirectContext.read_variables (st : DirectContext b api ptr ℓ id num width z mem)
    (calls : DirectProductMethods lib b build₀)
    (step : Transition lib (role b .direct16) (directVars b) mem after) :
    DirectWords b api ptr ℓ id num width z after := by
  have wire : Wired (role b .direct16) (directVars b) mem
      [rolePointer ptr (productSite b).profile] (directBaseSlots b) := by
    rw [←overwrite st.profile.arg,←allocated_value st.profile.cell]
    cases b
    · rw [←overwrite (st.transcript rfl)]
      exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,put,hold⟩ := calls.params.read_result (d := directVarSlot b) (fn := 109)
    step (by cases b <;> rfl) wire (by cases b <;> decide)
  have actual := (wire.saved.load (a₀ := geometryWord (profileRole ptr (productSite b).profile) 0)
    st.profile.outer).trans st.profile.vars
  refine ⟨st.kept hold,?_,Option.some.inj (read.symm.trans actual)⟩
  rw [put,←overwrite st.profile.arg,←allocated_value st.profile.cell]
  cases b
  · rw [←overwrite (st.transcript rfl)]
    rfl
  rfl

theorem DirectWords.read_width (st : DirectWords false api ptr ℓ id num width z mem)
    (calls : DirectProductMethods lib false build₀) (step : Transition lib 19 148 mem after) :
    DirectWords false api ptr ℓ id num width z after ∧ after (.localSlot 194) = .bits width := by
  have wire : Wired 19 148 mem [rolePointer ptr 2] (188 :: 192 :: directBaseSlots false) := by
    rw [←overwrite st.profile.arg,←allocated_value st.profile.cell]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨read,_,hold⟩ := (calls.width rfl).read_result (d := 194) (fn := 77) step
    rfl wire (by decide)
  have actual := (wire.saved.load (a₀ := geometryWord (profileRole ptr 2) 1)
    st.profile.outer).trans st.profile.dimension
  exact ⟨⟨st.toDirectContext.kept (hold.thin (by intro d h;exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))),
      (hold.slot_eq (d := 188) (by decide)).trans st.tx,
      (hold.slot_eq (d := 192) (by decide)).trans st.vars⟩,Option.some.inj (read.symm.trans actual)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
