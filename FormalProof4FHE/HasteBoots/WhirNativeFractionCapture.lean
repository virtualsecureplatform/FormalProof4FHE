module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateProduct
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRecord

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionCapture

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestFourRoots (Roots)
open WhirHonestPhaseReplay (Log log replay recorded collect exec)
open WhirHonestQueryPhases (capture derive)
open WhirHonestQuerySchedule (Job stage)
open WhirHonestNativeRecord (codec pack emit)
open WhirHonestNativeReplies (record replies bytesOf)
open WhirSharedMachine (shared)
open WhirPreludeReplay (observe observed)
open WhirHonestAdaptivePlan (value cost)
open WhirFixedAssignment (Fixed)
open OracleProgram (Program)
noncomputable section
variable {A B C : Type} {w : World}

theorem logged (p : Program A) :
    exec (log p) w = ((exec p w).2,(exec p w).2) := by
  unfold log exec
  rw [observed]
  rfl

theorem append (p : Program A) (f : A → Program B) :
    exec (collect p f) w =
      let front := exec p w
      let back := exec (f front.1) w
      ((front.1,back.1),front.2 ++ back.2) := by
  simp only [exec,collect,OracleProgram.run_bind,ObservationReplay.run_bind,
    OracleProgram.run,CanonicalTranscriptSampler.run_pure,List.append_nil]

/-- The two recorded phases run on the same world. The second phase
receives the actual output of the first via its logged answers. -/
theorem phases {u : Fixed} (p : Program A) (make : A → Job u)
    {x : A} {xs : Log} (h : exec p w = (x,xs)) :
    let ys := (exec (stage u (make x)) w).2
    exec (capture u p make) w = ((xs,ys),xs ++ ys) := by
  have eq := recorded p w
  rw [logged,h] at eq
  have valueEq : x = replay p xs := congrArg Prod.fst eq
  unfold capture
  rw [append]
  dsimp only
  rw [logged,logged,h]
  dsimp only [derive]
  rw [← valueEq]

theorem emitted (a : Program Roots) (b : Roots → Program A)
    {rs : Roots} {xs : Log} (issued : value a w = rs)
    (rest : (exec (b rs) w).2 = xs) :
    value (emit a b) w = codec.encode (pack rs) ++ xs.flatMap bytesOf ∧
      cost (emit a b) w = cost a w + xs.length := by
  unfold exec at rest
  unfold value at issued
  simp only [value,cost,emit,OracleProgram.run_bind,ObservationReplay.run_bind,
    record,observed,OracleProgram.run,CanonicalTranscriptSampler.run_pure,
    issued,rest,List.append_nil,List.length_append,and_self]

theorem bundled (a : Program Roots) (b : Roots → Program A) (p : Program B) (q : Program C)
    {rs : Roots} {xs ys : Log} (issued : value a w = rs)
    (rest : (exec (b rs) w).2 = xs ++ ys)
    (left : (exec p w).2 = xs) (right : (exec q w).2 = ys) :
    value (emit a b) w = codec.encode (pack rs) ++ replies p (shared w) ++ replies q (shared w) ∧
      cost (emit a b) w = cost a w + cost p w + cost q w := by
  obtain ⟨x,y⟩ := emitted a b issued rest
  unfold exec at left right
  rw [x,y]
  simp only [cost,replies,left,right,List.flatMap_append,List.length_append,List.append_assoc,Nat.add_assoc,and_self]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionCapture
