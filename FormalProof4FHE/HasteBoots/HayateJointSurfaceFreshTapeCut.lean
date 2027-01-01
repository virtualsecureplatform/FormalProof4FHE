module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeLabels

@[expose] public section
/-! Cut at the first occurrence of a mandatory letter and keep the intervening Rust calls. -/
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
variable {ids : List Nat} {plan : HayateRustFlow.Plan} {stage : Stage}
    {v : HayateRustEntry.Entry} {b : Bool}
structure Cut (α T : Type) where
  gap : List (Line α (State α T))
  hit : Option (Line α (State α T))
  rest : List (Line α (State α T))

def findCall (l : Nat) : List (Line α (State α T)) → Cut α T
  | [] => ⟨[],none,[]⟩
  | q::qs => if q.letter = l then ⟨[],some q,qs⟩
    else let c := findCall l qs
         ⟨q::c.gap,c.hit,c.rest⟩

def cutCall (l : Nat) (es : List (Line α (State α T))) : Cut α T :=
  if l = 0 then ⟨[],none,es⟩ else findCall l es

def Cut.Valid (l : Nat) (c : Cut α T) : Prop :=
  if l = 0 then c.gap = [] ∧ c.hit = none
  else (∀ e ∈ c.gap, e.letter ≠ l) ∧ ∃ e, c.hit = some e ∧ e.letter = l

theorem find_call (present : LabelsIn (l::ids) es) (nz : l ≠ 0) :
    (findCall l es).Valid l ∧ LabelsIn ids (findCall l es).rest := by
  unfold LabelsIn at *
  induction es with
  | nil => cases present
  | cons e es ih =>
    rw [findCall]
    by_cases h : e.letter = l
    · rw [ite_eq_left h]
      rw [List.map_cons,h,List.cons_sublist_cons] at present
      refine ⟨?_,present⟩
      simp [Cut.Valid,nz,h]
    rw [ite_eq_right h]
    have sub : List.Sublist (l::ids) (es.map (·.letter)) := by
      rw [List.map_cons] at present
      cases present with
      | cons _ sub => exact sub
      | cons_cons => contradiction
    obtain ⟨ok,rest⟩ := ih sub
    simp only [Cut.Valid,ite_eq_right nz] at ok ⊢
    exact ⟨⟨by simpa only [List.forall_mem_cons] using And.intro h ok.1,ok.2⟩,rest⟩

theorem cut_call (present : LabelsIn (if l = 0 then ids else l::ids) es) :
    (cutCall l es).Valid l ∧ LabelsIn ids (cutCall l es).rest := by
  by_cases h : l = 0
  · subst l
    exact ⟨⟨rfl,rfl⟩,present⟩
  rw [ite_eq_right h] at present
  rw [cutCall,ite_eq_right h]
  exact find_call present h

theorem split_call (n l : Nat) (es : List (Line α (State α T))) :
    let c := cutCall l es
    segmentTokens n es =
      segmentTokens n c.gap ++ (segmentTokens n c.hit.toList ++ segmentTokens n c.rest) := by
  simp only [cutCall]
  split
  · rfl
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [findCall]
    split
    · simp [segmentTokens]
    simp only [segmentTokens,List.flatMap_cons,List.append_assoc] at ih ⊢
    rw [ih]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
