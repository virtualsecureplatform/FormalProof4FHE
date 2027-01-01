module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateTraversal

@[expose] public section
/-! Locate the selected call and every unconsumed suffix in the original frame journal. -/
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
def Cut.Inside (c : Cut α T) (es : List (Line α (State α T))) :=
  ∀ q, c.hit = some q ∨ q ∈ c.rest → q ∈ es

theorem cut_inside (l : Nat) (es : List (Line α (State α T))) :
    (cutCall l es).Inside es := by
  unfold cutCall
  split
  · intro q hit
    exact hit.resolve_left (by simp)
  induction es with
  | nil => simp [findCall,Cut.Inside]
  | cons q es ih =>
    rw [findCall]
    split
    · simp [Cut.Inside,eq_comm]
    exact fun x hit => List.mem_cons_of_mem _ (ih _ hit)

theorem Cut.Inside.more {c : Cut α T} (here : c.Inside es) (l : Nat) :
    (cutCall l c.rest).Inside es := fun e hit => here e (.inr (cut_inside _ _ e hit))

theorem section_members (r : RoleSites) (es : List (Line α (State α T))) :
    let s := sections r es
    s.header.Inside es ∧ s.known.Inside es ∧ s.weights.Inside es ∧ s.product.Inside es ∧
    s.lookup.Inside es ∧ s.accumulator.Inside es ∧ s.last.Inside es := by
  have first := cut_inside r.header es
  have second := first.more r.known
  have third := second.more r.weights
  have fourth := third.more r.product
  have fifth := fourth.more r.lookup
  have sixth := fifth.more r.accumulator
  exact ⟨first,second,third,fourth,fifth,sixth,sixth.more r.last⟩

theorem Cut.Valid.event {c : Cut α T} (valid : c.Valid l) (inside : c.Inside es)
    (nz : l ≠ 0) (n : Nat) :
    ∃ q ∈ es, q.letter = l ∧ c.tokens n = issued n q.data.start q.data.stop := by
  rw [Cut.Valid,ite_eq_right nz] at valid
  obtain ⟨q,hit,letter⟩ := valid.2
  exact ⟨q,inside _ (.inl hit),letter,by simp [Cut.tokens,hit,segmentTokens]⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
