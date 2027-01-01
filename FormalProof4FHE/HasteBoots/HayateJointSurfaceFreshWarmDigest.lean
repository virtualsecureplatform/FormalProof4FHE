module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmBounds

@[expose] public section
/-! Count exactly the allocation for a branch of the trusted profile identifier. -/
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
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}

theorem ActionTree.id_step (tree : ActionTree α T n 37 l us)
    (slot : l ∈ [3,6,7]) : Warm 1 us := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at slot
  rcases slot with rfl | rfl | rfl <;> exact Warm.digest (tree.at_foreign rfl)

theorem profile_digest (raw : Accepts (library 37).code es)
    (calls : ActionEvents n 37 es) : Warm 1 (segmentTokens n es) := by
  obtain ⟨before,l,x,after,rfl,localCalls,chosen,next⟩ := (id_order raw).first
  obtain ⟨y,tail,rfl,done⟩ := fixed_next (l := 8) next
  cases done
  have silent : segmentTokens n before = [] := by
    refine (calls.restrict (es := before) (fun _ h => List.mem_append_left _ h)).effect
      (level := .silent) ?_ .fused 1
    intro q inside
    have which : q.letter ∈ [1,2,4,5] := (localCalls q inside).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with h | h | h | h <;> rw [h] <;> rfl
  have hit := (calls ⟨l,true,x⟩ (List.mem_append_right _ List.mem_cons_self)).id_step chosen
  have last : issued n y.start y.stop = [] :=
    (calls ⟨8,true,y⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).effect
      (level := .silent) rfl .fused 1
  unfold segmentTokens at silent ⊢
  simp only [List.flatMap_append,silent,List.nil_append,List.flatMap_cons,last,
    List.flatMap_nil,List.append_nil]
  exact hit

theorem ActionTree.profile (tree : ActionTree α T n i l us)
    (target : ((library i).sites l).target = .body 37) : Warm 1 us := by
  obtain ⟨_,rfl,accepted,steps⟩ := tree.at_body target
  exact profile_digest accepted steps


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
