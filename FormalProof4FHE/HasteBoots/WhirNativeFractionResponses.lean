module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSubdomain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionResponses
open ConcreteNTTBitReverse (word word_lt word_involutive)
open WhirCosetEvaluation (reverse_bit domain value addr)
open WhirMainInner (generator)
open WhirNativeFractionExtension (square)
open WhirGoldFour (K)
open WhirLogSelection (Case)
open WhirHonestCompleteResponse (config)
noncomputable section

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestChain (Setup state0 row0 path1)
open WhirHonestShift (claimed queried table)
open WhirHonestRound (Prefix sampled)
open WhirOodBinding (Edge Auxiliary put)
open WhirProofLoop (startResponse responseAt indexAt shift advance challenges)
open WhirSharedSumcheck (State)
open WhirNativeFractionSubdomain (reduce)
open WhirHonestQueries (opening lookup)
variable {U V : Type} {q g b k d t : ℕ} (edge : Edge U V q b k d t g) (w : World)
  (r : ℕ) (s : State K) (a : ℕ → K) (pre : Input) (res : WhirHonestStage.Result k)
local notation "Op" => WhirHonestStage.Result.out res
local notation "St" => WhirHonestStage.Result.stage res
local notation "Qs" => WhirProofRounds.Reply.queries (WhirProofLoop.Output.reply Op)
local notation "Draws" => WhirProofRounds.Queries.ordered Qs
local notation "Folded" => claimed a Op

def Fits (resp : Fin (2^b) → K) : Prop :=
  ∀ i, i.val ∈ (Qs).unique → resp i = value d Folded (domain (edge.w^(2^k)) b i)

variable (accepted : Prefix w r 9 q edge s pre res.stage res.out)

include accepted in
theorem later (size : b ≤ 32) (pos : 0 < t) (ctx : Digest) :
    Fits edge a res (responseAt q edge Op (opening w ctx r b (table edge a) (Qs).unique)) := by
  intro i hit
  have shape := sampled w r 9 q edge s pre St Op size pos accepted
  have eq : WhirProofRounds.values (opening w ctx r b (table edge a) (Qs).unique)
      (Qs).unique i.val = table edge a i.val := lookup _ 0 shape hit
  unfold responseAt
  simp only [eq,WhirHonestShift.cell]
  exact WhirCosetEvaluation.exact_fold WhirGoldFour.two (edge.params.2.1.trans (by decide))
    edge.half i d a (challenges (Op).trace)

theorem initial (aux : Auxiliary U V q g) (st : Setup) (x : WhirHonestStage.Result 2)
    (ok : Prefix w 0 9 q aux.first (state0 st) st.pre x.stage x.out) :
    Fits aux.first (row0 st) x (startResponse q aux st.eta (path1 aux w st x) x.out) := by
  have shape := sampled w 0 9 q aux.first (state0 st) st.pre x.stage x.out (by decide) (by decide) ok
  intro i hit
  exact WhirHonestResponse.sampled aux.first.w aux.first.half st.a st.m st.eta x.out i w
    st.inst.commitments.ctx st.tab shape hit

variable (resp : Fin (2^b) → K)
local notation "Shifted" => shift q edge s St Op resp

structure Matches : Prop where
  shape : WhirHonestSiblings.Shape b (Qs).unique
  point : ∀ i : Fin t, (Shifted).point i.succ =
    domain (generator b) b (indexAt b t Draws i)
  evaluation : ∀ i : Fin t, (Shifted).value i.succ =
    value d Folded (domain (generator b) b (indexAt b t Draws i))

include accepted in
theorem matchesShift (generatorEq : edge.w = generator (b+k)) (small : b+k ≤ 32) (pos : 0 < t)
    (agree : Fits edge a res resp) : Matches edge s a res resp := by
  have wEq : edge.w ^ (2^k) = generator b := by
    rw [generatorEq,WhirNativeFractionSubdomain.reduce small]
  refine ⟨sampled w r 9 q edge s pre St Op (by omega) pos accepted,?_,?_⟩
  · intro i
    simp only [shift,WhirProofLoop.update,Fin.cons_succ,wEq]
  · intro i
    have h := agree _ (queried edge s St Op w r 9 pre accepted i)
    rw [wEq] at h
    simp only [shift,WhirProofLoop.update,Fin.cons_succ]
    exact h

theorem preserves (fields : Matches edge s a res resp) (ood : WhirMultiProof.extValue
    (St).msg.ood = value d Folded (Op).reply.z)
    (sz : s.size = 2^k * 2^d)
    (ok : (advance k (St).checks (Op).trace (put s a)).Correct) :
    (put ((Shifted).next (Op).reply.gamma) Folded).Correct := by
  let e := advance k (St).checks (Op).trace (put s a)
  let c := WhirProofLoop.update edge.w b k d t (St).msg (Op).reply resp e
  have len : e.size = 2^d := by
    rw [show e.size = _ from WhirHonestWeights.length k (St).checks (Op).trace (put s a)]
    change s.size / 2^k = _
    rw [sz,Nat.mul_div_cancel_left _ (by positivity)]
  have row : e.row = Folded := (WhirHonestExecute.rows k (St).checks (Op).trace (put s a)).1
  have all : c.Points := by
    intro i
    change WhirSharedSumcheck.dot e.size e.row (WhirBooleanRows.table (c.point i) d) = c.value i
    rw [len,row]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [c,WhirProofLoop.update,Fin.cons_zero]
      exact ood.symm
    · change value d Folded ((Shifted).point i.succ) = (Shifted).value i.succ
      rw [fields.point,fields.evaluation]
  have good := WhirHonestShift.correct c (Op).reply.gamma ok all
  have eq : e = put (advance k (St).checks (Op).trace s) Folded :=
    WhirHonestShift.state_eq _ _ _ _ _
  unfold c at good
  rw [eq] at good
  exact good

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionResponses
