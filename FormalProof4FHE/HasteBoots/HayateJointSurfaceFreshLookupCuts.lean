module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceLookup

@[expose] public section
/-! Prove the nested child boundaries in both successful lookup algebra paths. -/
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
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
variable {r : GateWindows total}
/-- Positions within verify_inner_algebra, relative to its own entry.
The interval between begin_tree and the terminal sources contains the
layer verifier and all intervening public checks. -/
structure LookupCuts (α T : Type) where
  fork : Cut α T
  products : Cut α T
  top : Cut α T
  sources : Cut α T
  finish : Cut α T

def lookupCuts (es : List (Line α (State α T))) : LookupCuts α T :=
  let fork := cutCall 4 es
  let products := cutCall 5 fork.rest
  let top := cutCall 6 products.rest
  let sources := cutCall 15 top.rest
  let finish := cutCall 16 sources.rest
  ⟨fork,products,top,sources,finish⟩

def LookupCuts.Valid (s : LookupCuts α T) :=
  s.fork.Valid 4 ∧ s.products.Valid 5 ∧ s.top.Valid 6 ∧
  s.sources.Valid 15 ∧ s.finish.Valid 16

theorem lookup_cuts (order : Follows (library (algebraFor v)).plan es) :
    (lookupCuts es).Valid := by
  have labels : LabelsIn [4,5,6,15,16] es := calls_present order (by cases v <;> decide +kernel)
  obtain ⟨one,a⟩ := cut_call (l := 4) (ids := [5,6,15,16]) (es := es) labels
  obtain ⟨two,b⟩ := cut_call (l := 5) (ids := [6,15,16]) (es := (cutCall 4 es).rest) a
  let r := (lookupCuts es)
  obtain ⟨three,c⟩ := cut_call (l := 6) (ids := [15,16]) (es := r.products.rest) b
  obtain ⟨four,d⟩ := cut_call (l := 15) (ids := [16]) (es := r.top.rest) c
  obtain ⟨five,_⟩ := cut_call (l := 16) (ids := []) (es := r.sources.rest) d
  exact ⟨one,two,three,four,five⟩

theorem lookup_members (es : List (Line α (State α T))) :
    let s := lookupCuts es
    s.fork.Inside es ∧ s.products.Inside es ∧ s.top.Inside es ∧
    s.sources.Inside es ∧ s.finish.Inside es := by
  have a := cut_inside 4 es
  have b := a.more 5
  have c := b.more 6
  have d := c.more 15
  exact ⟨a,b,c,d,d.more 16⟩

def LookupCuts.join (n : Nat) (s : LookupCuts α T) :=
  s.fork.join n (s.products.join n (s.top.join n
    (s.sources.join n (s.finish.join n (s.finish.after n)))))

theorem join_lookup (n : Nat) (es : List (Line α (State α T))) :
    (lookupCuts es).join n = segmentTokens n es := by
  unfold LookupCuts.join lookupCuts Cut.after
  dsimp only
  rw [join_cut 16,join_cut 15,join_cut 6,join_cut 5,join_cut 4]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
