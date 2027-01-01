module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkSites

@[expose] public section
/-! Isolate service sites preserved by the scan, borrowing, and layout overlays. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateRustUllbcCall (Request)
open HayateRustEntry (Entry)
open Cells (Choice Services)
open Loop Loop.Wiring Loop.Wiring.Prelude
variable {ad : StatementAdapters} {r : RosterMethods} {read : PortReader α} {checker : PureFn}
    {radix : Radix} {other : Other} {svc : Services α T} {s : LinkServices α T}
    {req : Request} {x : Base T}
def baseSite (ad : StatementAdapters) (r : RosterMethods) (checker : PureFn) (i j : Nat) :=
  extraSite ad r checker i j && (vectorLoan i j).isNone &&
    (prefixReaders i j).isNone && !scopedFrame i

def linkTable (radix : Radix) (other : Other) (ad : StatementAdapters)
    (r : RosterMethods) (read : PortReader α) (checker : PureFn) (s : LinkServices α T) :=
  assembled radix other (scheduledInputs ad r read checker
    (protectedInputs radix (withMethods parameterMethod (withMethods vectorLoan
      (withMethods prefixReaders s.installedSites.services)))))

theorem link_select (free : baseSite ad r checker i j = true) :
    (linkTable radix other ad r read checker s).select i j x mem req =
      (s.select i j x mem req).asChoice.method x := by
  simp only [baseSite,extraSite,Bool.and_eq_true,Bool.not_eq_true',
    Option.isNone_iff_eq_none] at free
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ordinary,unused⟩,rows⟩,builds⟩,digits⟩,params⟩,loans⟩,pref⟩,scope⟩ := free
  rw [linkTable,scheduledInputs,ordinary_route ordinary unused]
  simp only [protectedInputs,withLayouts,rows,builds,withStorage,digits,withMethods,params,
    loans,pref,scope,Bool.false_eq_true,ite_false]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
