module
public import FormalProof4FHE.HasteBoots.HayateNativeReader

@[expose] public section
/-!
# Reading at the boundaries of a role

The phase decoder is called on a prefix of the actual tapes.
At the first GKR draw the entire early computation is fixed. Each
later product uses its own draw and possibly a different page.
-/
namespace FormalProof4FHE.HasteBoots.HayateReadSlots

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

theorem early (p : P) (l : List Tape) :
    (result (v p) l True).x = (v p).early.play.run l := by
  unfold result Role.play HayateRole.calls
  rw [serial,serial,serial,mapped]

theorem atStart (p : P) (l : List Tape) :
    jobs (v := v) p (l.take xs.length) = ((v p).registry (result (v p) l True).x).data := by
  rw [jobs,taken _ _ _ le_rfl,early]

variable (s : Contents fmt) (f : Fields u a b) (slot : ℕ)
  (run : Page → A → Parts s f) (provide : Context A)
  (x : s.Source) (p : P) (l : List Tape)

def Parsed := ∀ i : Index v, ∃ z : Page, reader slot run provide i z (l.take i.val) =
  some (sent s f x p (l.take i.val))

structure Scanned : Prop where
  first : ∀ i, i < xs.length → ∃ z info, provide z (l.take i) = some info ∧
    (run z info).introAt i = some (f.introData p i)
  middle : ∃ z info, provide z (l.take xs.length) = some info ∧
    mid n slot z (run z info).registry 0 =
      some (announced ((v p).registry (result (v p) l True).x).data 0)
  last : ∀ i, i < ys.length → ∃ z info,
    provide z (l.take (xs.length+(HayateGkr.calls j n).length+i)) = some info ∧
    (run z info).finalAt i = some (f.finalData p i)

theorem scan (len : l.length = (bill v).length) (ok : Parsed s f slot run provide x p l) :
    Scanned s f slot run provide p l := by
  have atDraw (i : ℕ) (lt : i < (bill v).length) :
      ∃ z info, provide z (l.take i) = some info ∧
        Matches s f slot z (l.take i) (run z info) x p := by
    obtain ⟨z,e⟩ := ok ⟨i,lt⟩
    exact ⟨z,(parsed _ _ _ _ _ _ _ _).mp e⟩
  have size : (bill v).length =
      xs.length + ((HayateGkr.calls j n).length + (ys.length + (HayateStage.calls d bs).length)) :=
    by simp only [bill,HayateRole.calls,List.length_append]
  have pos : 0 < (HayateGkr.calls j n).length := by
    simp only [HayateGkr.calls,List.length_append,List.length_replicate]
    omega
  constructor
  · intro i hi
    obtain ⟨z,info,e,_,m⟩ := atDraw i (by omega)
    refine ⟨z,info,e,?_⟩
    simpa only [List.length_take,min_eq_left (show i ≤ l.length by omega),hi,ite_true] using m
  · obtain ⟨z,info,e,_,m⟩ := atDraw xs.length (by omega)
    refine ⟨z,info,e,?_⟩
    simpa only [List.length_take,min_eq_left (show xs.length ≤ l.length by omega),
      lt_self_iff_false,ite_false,Nat.sub_self,pos,ite_true,atStart] using m
  intro i hi
  let t := xs.length + (HayateGkr.calls j n).length + i
  obtain ⟨z,info,e,_,m⟩ := atDraw t (by unfold t; omega)
  refine ⟨z,info,e,?_⟩
  have start : ¬ t < xs.length := by unfold t; omega
  have past : ¬ t-xs.length < (HayateGkr.calls j n).length := by unfold t; omega
  have rest : t-xs.length-(HayateGkr.calls j n).length = i := by unfold t; omega
  simpa only [List.length_take,min_eq_left (show t ≤ l.length by unfold t; omega),
    start,ite_false,past,rest,hi,ite_true] using m

end
end FormalProof4FHE.HasteBoots.HayateReadSlots
