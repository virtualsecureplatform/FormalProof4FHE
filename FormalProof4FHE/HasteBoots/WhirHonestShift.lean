module
public import FormalProof4FHE.HasteBoots.WhirHonestTerminal

@[expose] public section
/-! Preserve a correct weighted claim through a shift. The verifier
only needs the response at indices actually drawn, including repeats. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestShift
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirSharedSumcheck (Shift State dot folds shift_eq)
open WhirProofLoop (Stage Output indexAt indexed shift advance challenges update)
open WhirOodBinding (Edge put)
open WhirProofRounds (Message Reply)
open WhirCosetEvaluation (value domain)
open WhirMultiProof (extValue)
open WhirHonestRound (Prefix)
noncomputable section

theorem correct (c : Shift) (gamma : K) (ok : c.base.Correct) (points : c.Points) :
    (c.next gamma).Correct := by
  have zero : c.gaps = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Shift.gaps,Fin.cons_zero,sub_eq_zero.mpr ok]
      rfl
    · rw [Shift.gaps,Fin.cons_succ,sub_eq_zero.mpr (points j)]
      rfl
  apply sub_eq_zero.mp
  change dot c.base.size c.base.row (c.next gamma).weight - (c.next gamma).sigma = 0
  rw [← shift_eq,zero]
  simp [WhirAuxLinear.combine]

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

def claimed (a : ℕ → K) (o : Output k) := folds (List.ofFn (challenges o.trace)) a

theorem state_eq (n : ℕ) (msg : Fin n → WhirPublicRounds.Poly) (out : WhirProofLoop.Record n)
    (e : State K) (row : ℕ → K) :
    advance n msg out (put e row) =
      put (advance n msg out e) (folds (List.ofFn (challenges out)) row) := by
  induction n generalizing e row with
  | zero => simp [advance,folds]
  | succ n ih =>
    rw [advance,advance,List.ofFn_succ,folds]
    exact ih (Fin.tail msg) (Fin.tail out)
      (e.next (WhirPublicRounds.values (msg 0)) (out 0).2)
      (WhirSharedSumcheck.fold row (out 0).2)

theorem shifted (h : Prefix w round fuel q edge s pre st o)
    (sz : s.size = 2^k * 2^d)
    (ok : (advance k st.checks o.trace (put s a)).Correct)
    (ood : extValue st.msg.ood = value d (claimed a o) o.reply.z)
    (hits : ∀ i : Fin (2^b), i.val ∈ o.reply.queries.unique →
      resp i = value d (claimed a o) (domain (edge.w^(2^k)) b i)) :
    (put ((shift q edge s st o resp).next o.reply.gamma) (claimed a o)).Correct := by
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
open WhirProofLoop (responseAt)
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
    (put ((shift q edge s st o (responseAt q edge o op)).next o.reply.gamma)
      (claimed a o)).Correct := by
  have good := (WhirHonestExecute.replay w edge.profile round fuel k (put s a) 0 pre
    (st.checks,o.trace) ok (2^d) sz gen).2.1
  refine shifted edge s st o _ a w round fuel pre h sz good ood ?_
  intro i mem
  have shape := WhirHonestRound.sampled w round fuel q edge s pre st o size pos h
  have eq : WhirProofRounds.values (opening w ctx round b (table edge a) o.reply.queries.unique)
      o.reply.queries.unique i.val = table edge a i.val := lookup _ 0 shape mem
  unfold responseAt
  simp only [eq,cell]
  exact exact_fold WhirGoldFour.two (edge.params.2.1.trans (by decide)) edge.half i d a
    (challenges o.trace)

open WhirGroundQueries (answer)
open WhirProofRounds (exchange authenticate)
open WhirProofLoop (after roundProgram)
open WhirMultiProof (ext)

theorem carry (ctx : Digest) (size : b ≤ 32) (pos : 0 < t) (sz : s.size = 2^k * 2^d)
    (ok : (put s a).Correct)
    (gen : WhirHonestExecute.generate w edge.profile round fuel k (put s a) 0 pre =
      some (st.checks,o.trace))
    (reply : answer (exchange edge.profile round fuel b t g st.msg (after pre o)) w = some o.reply)
    (ood : extValue st.msg.ood = value d (claimed a o) o.reply.z) :
    let op := opening w ctx round b (table edge a) o.reply.queries.unique
    let root := WhirHonestTree.root w (fun i => ext ctx round i) (table edge a) b
    answer (roundProgram round fuel q edge s pre st fun js =>
      authenticate ctx root round b js op) w = some o ∧
    (put ((shift q edge s st o (responseAt q edge o op)).next o.reply.gamma)
      (claimed a o)).Correct := by
  have h : Prefix w round fuel q edge s pre st o :=
    ⟨(WhirHonestExecute.replay w edge.profile round fuel k (put s a) 0 pre
      (st.checks,o.trace) ok (2^d) sz gen).1,reply⟩
  exact ⟨WhirHonestRound.extension w round fuel q edge s pre st o ctx (table edge a) size pos h,
    extension edge s st o a w round fuel pre ctx size pos h sz ok gen ood⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestShift
