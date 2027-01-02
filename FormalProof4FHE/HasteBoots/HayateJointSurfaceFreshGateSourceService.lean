module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceResult

@[expose] public section
/-! Read a pure service response through both the ordinary table and its checked write scope. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
open HayateFlow (Cursor)
open HayateRustTokens (Token)
open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustGkr (sourceName)
variable {tag : Erasure.Note α} {state : T} {initial stop₀ : Cursor}
    {ts : List Token} {logs : List Bytes} {out : Output i j mem req} {rule : ActionRule}
    {ad : StatementAdapters} {r : RosterMethods} {reader : PortReader α} {checker : PureFn}
    {test : Reply → Prop} {method : CostMethod} {a : ServiceAction α T i j mem req}
variable {schedule : InitialSchedule} {writer₀ : HeaderWriter}
def availableRead (ad : StatementAdapters) (r : RosterMethods) (checker : PureFn) (i j : Nat) :=
  extraSite ad r checker i j && (vectorLoan i j).isNone && (prefixReaders i j).isNone

theorem installed_choice (f : PureFn) (ordinary : Cells.deferred i j = false) :
    (installRead (α := α) (T := T) (mem := mem) (req := req) ordinary f).asChoice =
      pureChoice f i j mem req := by
  rw [pureChoice,dite_eq_left ordinary,installRead]
  cases f mem req.values <;> rfl

theorem LinkServices.protected_read
    (ok : (linkTable radix other ad r reader checker s).Handles obj setup w device)
    (free : availableRead ad r checker i j = true)
    (ordinary : Cells.deferred i j = false)
    (site : ∀ x m q, s.select i j x m q = installRead ordinary f) :
    ReadOnlyAt (monitored (linkTable radix other ad r reader checker s) obj setup w device)
      i j f := by
  simp only [availableRead,extraSite,Bool.and_eq_true,Bool.not_eq_true',
    Option.isNone_iff_eq_none] at free
  obtain ⟨⟨⟨⟨⟨⟨⟨base,unused⟩,rows⟩,builds⟩,digits⟩,params⟩,loans⟩,pref⟩ := free
  apply read_only_method ok
  intro x m q
  rw [linkTable,scheduledInputs,ordinary_route base unused]
  simp only [protectedInputs,withLayouts,rows,builds,withStorage,digits,withMethods,params,
    loans,pref,Bool.false_eq_true,ite_false]
  have exactChoice : s.installedSites.services.select i j x m q = pureChoice f i j m q := by
    change (s.select i j x m q).asChoice = _
    rw [site,installed_choice]
  rw [exactChoice,check_pure,ite_self]
  exact method_pure ordinary x m q f

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
