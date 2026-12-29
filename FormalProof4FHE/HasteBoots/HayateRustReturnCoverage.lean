module
public import FormalProof4FHE.HasteBoots.HayateRustReturnAgreement
public import FormalProof4FHE.HasteBoots.HayateRustReturnedObjects

@[expose] public section
/-!
# Normal paths either observe a value or use a local procedure
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnCoverage

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustReturnValues
open HayateRustUnmarked (Clear)
open HayateRustReturnCheck
open HayateRustReturnAgreement (edits)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α} {bank : Bank α} {model : Model α}
    {i pc : Nat} {ref : SiteRef} {v : Value α}
/-- On entry to this block, a path that has not observed the result
    must still reach a marker or a digest. Zero means a normal exit.
    The extra cuts in the profile hash follow the two disabled hashes. -/
def needed (i pc : Nat) : Bool :=
  pc != 0 && (if i = profileHash.id then decide (pc ≤ 25) && pc != 18 && pc != 22
    else !(afterDigest i).2.contains pc)

def alternative (i : Nat) (ref : SiteRef) : Bool :=
  i == profileHash.id && (ref.letter == 3 || ref.letter == 7)

def marks (i : Nat) : Instruction → Bool
  | .visit ref =>
    origin i ref == .digest || origin i ref == .register ||
    (origin i ref == .zero && i == beep.id) || alternative i ref
  | _ => false

def reaches (i : Nat) : Terminator → Bool
  | .abort => true
  | .ret _ => false
  | .jump j | .drop j | .assertOk j | .invoke _ _ j => needed i (j+1)
  | .bool _ x y _ => needed i (x+1) && needed i (y+1)
  | .switchInt _ table j =>
    needed i (j+1) && table.all (fun z => needed i (z.2+1))

def block (i : Nat) (b : Block) : Bool :=
  !(needed i (b.number+1)) || b.instructions.any (marks i) || reaches i b.endOp

def mandatory (i : Nat) : Bool := needed i 1 && (methods i).blocks.all (block i)

def gathers (i : Nat) : Bool :=
  [knownLoop.id,extractLoop.id,rotationLoop.id,slotDigests.id,drawRows.id].contains i

/-- Every method outside these three classes must have an installed
    procedure. In particular, a singleton commitment can skip hashing. -/
def residual := (List.range 183).filter fun i =>
  !(localResult i || gathers i || mandatory i)

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 65000 in
theorem remaining : residual =
    [zero.id,packedRounds.id,packedVisits.id,zeroRounds.id,checks.id,taus.id,
     paramContexts.id,matrixPoint.id,helper21.id,topProducts.id,startProducts.id,
     productLayers.id,directUsed.id,helper38.id,helper39.id,helper40.id,
     stackedUsed.id,directIssue.id,repeatProducts.id,productLayer.id,helper54.id,
     variablePoint.id,stageWeights.id,stackedIssue.id,tupleDraw.id,productCubics.id,
     variableStep.id,commitRoots.id,quadraticSteps.id,indices.id,extensionPath.id,
     multiPath.id,helper92.id,helper98.id,tableLeaves.id] := by decide +kernel

theorem categories (bound : i < 183) :
    localResult i = true ∨ gathers i = true ∨ mandatory i = true ∨ i ∈ residual := by
  by_cases h : (localResult i || gathers i || mandatory i) = true
  · simp only [Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr (List.mem_filter.mpr
    ⟨List.mem_range.mpr bound, by simp [h]⟩)))
theorem digest (atSite : origin i ref = .digest) :
    edits model i a bank ref v ≠ [] := by
  unfold origin at atSite
  dsimp only at atSite
  split at atSite
  · rename_i h
    simp only [edits,h,ite_true,ne_eq,List.cons_ne_nil,not_false_eq_true]
  split at atSite <;> try contradiction
  split at atSite <;> contradiction

theorem zero_mark (atSite : origin i ref = .zero) (disabled : a.arg 6 = .word 0) :
    edits model i a bank ref v ≠ [] := by
  unfold origin at atSite
  dsimp only at atSite
  split at atSite
  · split at atSite <;> contradiction
  rename_i skip
  unfold edits
  dsimp only
  rw [ite_eq_right skip]
  split at atSite
  · contradiction
  · rename_i found
    rw [source,readArgs,found]
    simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,mask]
    split <;> simp only [compute,Cell.unary,written,disabled,ite_true,
      ne_eq,List.cons_ne_nil,not_false_eq_true]
  split at atSite <;> contradiction

theorem writes (atSite : marks i (.visit ref) = true)
    (disabled : i = beep.id → a.arg 6 = .word 0)
    (live : alternative i ref ≠ true) : edits model i a bank ref v ≠ [] := by
  simp only [marks,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at atSite
  rcases atSite with ((one|two)|⟨three,beep⟩)|dead
  · exact digest one
  · rw [HayateRustReturnAgreement.register two]
    exact List.cons_ne_nil _ _
  · exact zero_mark three (disabled beep)
  exact False.elim (live dead)
end
end FormalProof4FHE.HasteBoots.HayateRustReturnCoverage
