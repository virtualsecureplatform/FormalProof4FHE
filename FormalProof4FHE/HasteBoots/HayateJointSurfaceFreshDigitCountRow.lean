module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitCountGrid

@[expose] public section
/-! Trace the batch index, row length, and successful comparison to a submitted gate. -/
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
open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcBranchReads (present)

def SizedDigitRow (digits : List Datum) (n : Nat) :=
  ∃ row, digits[n]? = some (.vector row) ∧ row.length = 13

theorem ReadOnlyAt.element_length (reader : ReadOnlyAt lib i j vecLen)
    (tr : Transition lib i j mem after) (pc : producer i j = some (d,fn))
    (wire : Wired i j mem [.pointer (.element ptr n) none] [])
    (out : OuterRef ptr) (data : ptr.load mem = some (.vector rows)) :
    ∃ row, rows[n]? = some (.vector row) ∧ Loop.Word after d row.length := by
  obtain ⟨_,kept,_,len⟩ := reader.apply_wired tr pc wire (by simp)
  have actual := (kept.load out).trans data
  simp only [vecLen,Loop.StdLib.length,vectorLen,Datum.target,Addr.load,actual,
    Datum.elements,Option.bind_eq_bind,Option.bind_some] at len
  obtain ⟨_,eq,_⟩ := Option.map_eq_some_iff.mp len
  obtain ⟨_,get,_⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨obj,selected,size⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨item,atRow,live⟩ := Option.bind_eq_some_iff.mp selected
  cases obj <;> try contradiction
  rename_i row
  have found := atRow.trans (congrArg some (present live))
  refine ⟨row,found,reader.vec_length tr pc wire out ?_⟩
  simp only [Addr.load,data,Option.bind_eq_bind,Option.bind_some,Datum.elements,found]
  rfl

theorem CountMethods.batch_row (methods : CountMethods lib)
    (src₀ : KeyPacket api packet mem) (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (index : mem (.localSlot 105) = .bits n)
    (first : Transition lib 20 153 mem m₀) (second : Transition lib 20 155 m₀ after) :
    ∃ row, digits[n]? = some (.vector row) ∧ Loop.Word after 144 row.length := by
  obtain ⟨ℓ,_,cell,ref⟩ := src₀
  have wire : Wired 20 153 mem [.pointer (digitAddr api ℓ) none,.bits n] [] := by
    rw [←overwrite ref,←overwrite index]
    cases api <;> first | contradiction | exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,loan,saved⟩ := methods.row.vec_index (d := 146) (fn := 503) first rfl wire
    (digit_outer api ℓ) (data _ _ cell)
  refine methods.size.element_length (fn := 153) second rfl ?_ (digit_outer api ℓ) saved
  rw [←overwrite loan]
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩

set_option maxHeartbeats 180000000 in
theorem batch_row_path :
    edgeChecks 20 (fun a b => b != 157 || a == 155) = true ∧
    edgeChecks 20 (fun a b => b != 155 || a == 153) = true ∧
    checksZero 20 157 160 143 = true ∧
    safeAt [105] 20 153 = true ∧ safeAt [105] 20 155 = true := by decide +kernel

theorem CountMethods.sized_row (methods : CountMethods lib)
    (start : KeyFrame false k origin) (packet₀ : KeyPacket api packet origin)
    (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (safe : Storage lib) (seen : Before lib 20 157 origin mem)
    (index : mem (.localSlot 105) = .bits n)
    (pass : OnEdge lib 20 157 160 mem after) : SizedDigitRow digits n := by
  obtain ⟨len,idx,zero,left,right⟩ := batch_row_path
  obtain ⟨_,atLen,get⟩ := incoming_only seen (by decide) (by decide) len
  obtain ⟨_,prior,first⟩ := incoming_only atLen (by decide) (by decide) idx
  have saved := ((first.count_hop methods).kept left).trans ((get.count_hop methods).kept right)
  have src₀ := packet₀.saved (safe.key_live start std read prior rfl).inputs
  obtain ⟨row,found,size⟩ := methods.batch_row src₀ shape data
    ((saved.slot_eq List.mem_cons_self).symm.trans index) first.transition get.transition
  have expected := (safe.key_live start std read seen rfl).digits
  refine ⟨row,found,pass.equal_words (by decide) zero ?_ size.2 (by decide)⟩
  rw [←overwrite expected,←size.store]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
