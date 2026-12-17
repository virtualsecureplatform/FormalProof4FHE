module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteSegment

@[expose] public section
/-! Preserve the sumcheck claim through a main opening at every queried index. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteMiddle
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirSharedSumcheck (Shift State dot folds shift_eq)
open WhirProofLoop (Stage Output indexAt indexed advance challenges update)
open WhirOodBinding (put)
open WhirMainFold (Edge)
open WhirHonestShift (claimed correct state_eq)
open WhirProofRounds (Message Reply)
open WhirCosetEvaluation (value domain)
open WhirMultiProof (extValue)
open WhirGroundQueries (answer)
open WhirProofRounds (exchange authenticate)
open WhirProofLoop (after execute)
open WhirHonestSiblings (Shape)
noncomputable section

variable {S R : Type} {b k d t g : ℕ} (w : World) (round fuel q : ℕ)
    (edge : Edge S R q b k d t g) (s : State K) (pre : Input) (stage : Stage k) (o : Output k)

def Prefix :=
  answer (execute edge.profile round fuel k stage.checks 0 pre s.sigma) w = some o.trace ∧
  answer (exchange edge.profile round fuel b t g stage.msg (after pre o)) w = some o.reply

theorem sampled (size : b ≤ 32) (pos : 0 < t)
    (h : Prefix w round fuel q edge s pre stage o) : Shape b o.reply.queries.unique :=
  WhirHonestQueries.exchanged (w := w) (pr := edge.profile) (round := round) (fuel := fuel)
    (msg := stage.msg) (pre := after pre o) (out := o.reply) (g := g) size pos ⟨h.2,List.Sublist.refl _⟩

variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
    (s : State K) (st : Stage k) (o : Output k) (resp : Fin (2^b) → K)
    (a : ℕ → K) (w : World) (round fuel : ℕ) (pre : Input)

theorem queried (h : Prefix w round fuel q edge s pre st o) (i : Fin t) :
    (indexAt b t o.reply.queries.ordered i).val ∈ o.reply.queries.unique := by
  have pass : WhirForkExecution.Passed w _
      (WhirProofRounds.exchange edge.profile round fuel b t g st.msg
        (WhirProofLoop.after pre o)) o.reply := ⟨h.2,List.Sublist.refl _⟩
  obtain ⟨_,_,rest⟩ := WhirForkExecution.split pass
  obtain ⟨qs,hq,rest⟩ := WhirForkExecution.split rest
  obtain ⟨_,_,ret⟩ := WhirForkExecution.split rest
  have eq : qs = o.reply.queries :=
    congrArg Reply.queries (WhirForkExecution.returned ret)
  have order := (WhirProofRounds.drawn hq).2.2.2.1
  rw [eq,WhirJointQueries.positions_eq] at order
  rw [WhirProofRounds.Queries.unique,List.mem_dedup,List.mem_mergeSort,order,indexed]
  exact List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

theorem shifted (h : Prefix w round fuel q edge s pre st o)
    (sz : s.size = 2^k * 2^d)
    (ok : (advance k st.checks o.trace (put s a)).Correct)
    (ood : extValue st.msg.ood = value d (claimed a o) o.reply.z)
    (hits : ∀ i : Fin (2^b), i.val ∈ o.reply.queries.unique →
      resp i = value d (claimed a o) (domain (edge.w^(2^k)) b i)) :
    (put (WhirMainWire.shift edge s st o resp) (claimed a o)).Correct := by
  let e := advance k st.checks o.trace (put s a)
  have len : e.size = 2^d := by
    rw [show e.size = _ from WhirHonestWeights.length k st.checks o.trace (put s a)]
    change s.size / 2^k = _
    rw [sz,Nat.mul_div_cancel_left _ (by positivity)]
  have row : e.row = claimed a o := (WhirHonestExecute.rows k st.checks o.trace (put s a)).1
  let c := update edge.w b k d t st.msg o.reply resp e
  have points : c.Points := by
    intro i
    change dot e.size e.row (WhirBooleanRows.table (c.point i) d) = c.value i
    rw [len,row]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [c,update,Fin.cons_zero]
      exact ood.symm
    · simp only [c,update,Fin.cons_succ]
      exact (hits _ (queried edge s st o w round fuel pre h j)).symm
  have good := correct c o.reply.gamma ok points
  have eq : e = put (advance k st.checks o.trace s) (claimed a o) := by
    exact state_eq k st.checks o.trace s a
  unfold c at good
  rw [eq] at good
  exact good

open WhirCosetEvaluation (addr exact_fold)

open WhirMultiProof (Quartic)
open WhirHonestQueries (opening lookup)
open NativeRootMessage (Digest)

def table (i : ℕ) (j : Fin (2^k)) : Quartic :=
  if h : i < 2^b then
    WhirClaimWords.encode
      (value (d+k) a (domain edge.w (b+k) (addr (b := b) ⟨i,h⟩ j))) (fun _ => false)
  else 0

theorem cell (i : Fin (2^b)) (j : Fin (2^k)) :
    extValue (table edge a i.val j) = value (d+k) a (domain edge.w (b+k) (addr i j)) := by
  rw [table,dite_eq_left i.isLt,WhirClaimWords.decoded]

theorem extension (ctx : Digest) (size : b ≤ 32) (pos : 0 < t)
    (h : Prefix w round fuel q edge s pre st o) (sz : s.size = 2^k * 2^d)
    (ok : (put s a).Correct)
    (gen : WhirHonestExecute.generate w edge.profile round fuel k (put s a) 0 pre =
      some (st.checks,o.trace))
    (ood : extValue st.msg.ood = value d (claimed a o) o.reply.z) :
    let op := opening w ctx round b (table edge a) o.reply.queries.unique
    (put ((WhirMainWire.shift edge s st o (WhirMainOpenings.answer edge.w (challenges o.trace) op o.reply.queries)))
      (claimed a o)).Correct := by
  have good := (WhirHonestExecute.replay w edge.profile round fuel k (put s a) 0 pre
    (st.checks,o.trace) ok (2^d) sz gen).2.1
  refine shifted edge s st o _ a w round fuel pre h sz good ood ?_
  intro i mem
  have shape := sampled w round fuel q edge s pre st o size pos h
  have eq : WhirProofRounds.values (opening w ctx round b (table edge a) o.reply.queries.unique)
      o.reply.queries.unique i.val = table edge a i.val := lookup _ 0 shape mem
  unfold WhirMainOpenings.answer
  simp only [eq,cell]
  exact exact_fold WhirGoldFour.two (edge.width.trans (by decide)) edge.half i d a
    (challenges o.trace)

open WhirMainWire (Cursor middle)
open WhirHonestStage (Result)
open WhirHonestPrepare (success)
open WhirHonestCompleteSegment (Ready segment)

variable (ctx : Digest) (r : Result k)

def root := WhirHonestTree.root w (fun i => WhirMultiProof.ext ctx round i) (table edge a) b
def path := opening w ctx round b (table edge a) r.out.reply.queries.unique
def nextState := WhirMainWire.shift edge s r.stage r.out
  (WhirMainOpenings.answer edge.w (challenges r.out.trace)
    (path edge a w round ctx r) r.out.reply.queries)

theorem carry {commit : (ℕ → K) → Digest} (pos : 0 < t) (sz : s.size = 2^k * 2^d)
    (ok : (put s a).Correct)
    (h : Ready edge w round fuel s a pre commit r) :
    answer (middle ctx fuel edge round r.stage (path edge a w round ctx r)
      ⟨s,pre,root edge a w round ctx⟩) w =
      some ⟨nextState edge s a w round ctx r,r.out.reply.post,commit (claimed a r.out)⟩ ∧
    (put (nextState edge s a w round ctx r) (claimed a r.out)).Correct := by
  have small : b ≤ 32 := (Nat.le_add_right b k).trans (edge.width.trans (by decide))
  have hp : Prefix w round fuel q edge s pre r.stage r.out :=
    ⟨(WhirHonestExecute.replay w edge.profile round fuel k (put s a) 0 pre
      (r.stage.checks,r.out.trace) ok (2^d) sz h.checks).1,h.reply⟩
  refine ⟨?_,extension edge s r.stage r.out a w round fuel pre ctx small pos hp sz ok h.checks h.ood⟩
  rw [middle,success]
  refine ⟨r.out,(segment _ _ _ _ _ _ _ _ _ ok sz h).1,?_⟩
  rw [success]
  refine ⟨(),WhirHonestQueries.accepted _ _ _ _ _ _ (sampled _ _ _ _ _ _ _ _ _ small pos hp),?_⟩
  rw [← h.next]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteMiddle
