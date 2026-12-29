module
public import FormalProof4FHE.HasteBoots.HayateReadSlots

@[expose] public section
/-!
# The first request in the opening phase

The phase decoder is called on a prefix of the actual tapes.
The opening verifier draws at least one coin. At that first draw
the reader sees exactly the earlier challenges and must already
report the initial header and the normalized request.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpeningIndex

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateStagePrefix (Format)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update result)
open HayateRepresentable (serial mapped taken)
open HayatePublication (Index)
open HayateHistory (Page)
open HayateSubmissions (Fields jobs)
open HayatePublicMessages (Contents sent)
open HayateReadPhases (Parts Matches mid)
open HayateBranches (announced)
open HayateNativeReader (Context reader parsed)
open HayateExecution (bill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {P X Y A : Type} {k r d g j n : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}
    {fmt : Format d r bs}


def beginAt (xs : List Bool) (j n : ℕ) (ys : List Bool) :=
  xs.length + (HayateGkr.calls j n).length + ys.length

theorem bound (v : P → Role r d g j n bs X Y xs ys) :
    beginAt xs j n ys < (bill v).length := by
  simp only [beginAt,bill,HayateRole.calls,HayateStage.calls,HayateBatchScript.bill,
    List.length_append,List.length_cons]
  omega

variable (s : Contents fmt) (f : Fields u a b) (slot : ℕ)
  (run : Page → A → Parts s f) (provide : Context A)
  (x : s.Source) (p : P) (l : List Tape) (test : Page → List Tape → Prop)

def Checked := ∀ i : Index v, ∃ z : Page, test z (l.take i.val) ∧
  reader slot run provide i z (l.take i.val) = some (sent s f x p (l.take i.val))

theorem opening (len : l.length = (bill v).length)
    (ok : Checked s f slot run provide x p l test) :
    let past := l.take (beginAt xs j n ys)
    ∃ z info, test z past ∧ provide z past = some info ∧
      (run z info).header = s.initial x ∧ (run z info).opening 0 = some (s.opening x 0) := by
  obtain ⟨z,h,e⟩ := ok ⟨_,bound v⟩
  obtain ⟨info,c,header,match_⟩ := (parsed ..).mp e
  refine ⟨z,info,h,c,?_,?_⟩
  · refine HayatePublicMessages.full s ?_ _ _ header
    rw [List.length_take,len,min_eq_left (bound v).le]
    unfold beginAt
    omega
  have length : (l.take (beginAt xs j n ys)).length = beginAt xs j n ys := by
    rw [List.length_take,len,min_eq_left (bound v).le]
  have first : ¬ beginAt xs j n ys < xs.length := by unfold beginAt; omega
  have second : ¬ beginAt xs j n ys - xs.length < (HayateGkr.calls j n).length := by
    unfold beginAt; omega
  have tail : beginAt xs j n ys - xs.length - (HayateGkr.calls j n).length = ys.length := by
    unfold beginAt; omega
  simpa only [length,first,second,ite_false,tail,lt_self_iff_false,Nat.sub_self] using match_

theorem middle (len : l.length = (bill v).length)
    (ok : Checked s f slot run provide x p l test) :
    ∃ z info, provide z (l.take xs.length) = some info ∧
      mid n slot z (run z info).registry 0 =
        some (announced ((v p).registry (result (v p) l True).x).data 0) :=
  (HayateReadSlots.scan s f slot run provide x p l len fun i => by
    obtain ⟨z,_,e⟩ := ok i
    exact ⟨z,e⟩).middle

end
end FormalProof4FHE.HasteBoots.HayateOpeningIndex
