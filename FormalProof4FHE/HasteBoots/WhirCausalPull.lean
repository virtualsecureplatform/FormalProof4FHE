module
public import FormalProof4FHE.HasteBoots.WhirCausalQueries

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalPull
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output roundProgram challenges update indexAt responseAt)
open WhirForkExecution (Check Passed split returned)
open WhirSharedSumcheck (State)
open WhirOodBinding (Edge Root Pulled Config shift_eval)
open WhirCosetEvaluation (inverses domain value)
open WhirCosetFold (fold)
open WhirMultiProof (extValue extWord)
open WhirTrialBuilder (attempt selected)
open WhirCausalQueries (Tested)
open WhirSharedMachine (history)
open WhirMerkleCache (cache)
noncomputable section

variable {S R : Type} {q b k d t g round fuel : ℕ} {u : World} {log : List Observation}
    {edge : Edge S R q b k d t g} {s : State K} {pre : Input}
    {p : Stage k} {o : Output k} {opening : List ℕ → Check Unit}

def Matches (omega : K) (o : Output k) (word : Word b k) (response : Fin (2^b) → K) :=
  ∀ l : Fin (2^b), l.val ∈ o.reply.queries.unique →
    fold (inverses omega k l) k (word l) (challenges o.trace) = response l

def Recovers (cfg : Config b k d t g) (p : Stage k) (o : Output k) (word : Word b k)
    (response : Fin (2^b) → K) (dst : Root d) :=
  ∀ e : State K, e.size = 2^d → dst.near e.row →
    (update cfg.w b k d t p.msg o.reply response e).Points →
      Pulled (cfg.src word) (challenges o.trace) e.row

theorem valid {word : Word b k} {dst : Root d} {response : Fin (2^b) → K}
    (ok : Passed u log (roundProgram round fuel q edge s pre p opening) o)
    (unique : WhirCausalOod.Unique dst o.reply.z)
    (agrees : Matches edge.w o word response)
    (e : State K) (size : e.size = 2^d) (near : dst.near e.row)
    (pts : (update edge.w b k d t p.msg o.reply response e).Points) :
    WhirFoldTransfer.valid edge.w d t g (attempt p o word dst) u ∧
    value d e.row o.reply.z = extValue p.msg.ood := by
  have eqn := shift_eval (c := update edge.w b k d t p.msg o.reply response e) size pts
  have eval : value d e.row o.reply.z = extValue p.msg.ood := by
    simpa [update] using eqn (0 : Fin (t+1))
  refine ⟨?_,eval⟩
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨a,draw,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,len,pow,order,_⟩ := WhirProofRounds.drawn draw
  refine ⟨len,pow,?_⟩
  intro j hj
  simp only [attempt,selected,unique _ near _ eval] at hj ⊢
  rw [← order] at hj
  have mem := hj
  rw [order,WhirJointQueries.positions_eq,List.mem_dedup,List.mem_mergeSort,List.mem_map] at hj
  obtain ⟨l,hl,rfl⟩ := hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
  refine ⟨_,rfl,?_⟩
  rw [agrees _ mem, WhirOodBinding.value_congr (WhirOodBinding.represents_poly d e.row)]
  have h := eqn i.succ
  simp only [update,Fin.cons_succ,order,WhirJointQueries.positions_eq,WhirProofLoop.indexed] at h
  exact h.symm

theorem recover {word : Word b k} {dst : Root d} {response : Fin (2^b) → K}
    (ok : Passed u log (roundProgram round fuel q edge s pre p opening) o)
    (folds : WhirCausalFold.Recovers edge.toConfig word (challenges o.trace))
    (unique : WhirCausalOod.Unique dst o.reply.z)
    (test : Tested edge.toConfig (attempt p o word dst) u)
    (agrees : Matches edge.w o word response) :
    Recovers edge.toConfig p o word response dst := by
  intro e size near pts
  obtain ⟨checked,eval⟩ := valid ok unique agrees e size near pts
  exact WhirCausalMachine.recover (cfg := edge.toConfig) folds unique
    (extValue p.msg.ood) (test checked) near eval

theorem opened (ok : Passed u log (roundProgram round fuel q edge s pre p opening) o) :
    Passed u log (opening o.reply.queries.unique) () := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,auth,ret⟩ := split rest
  obtain rfl := returned ret
  exact auth

variable (run : S → OracleMachine.Command S R) (st : S)

theorem middle {ctx root : Digest} {op : WhirProofRounds.Opening k}
    (clean : ¬ WhirMultiProof.Collision (cache run st q u))
    (ok : Passed u (history run q st u).2
      (roundProgram round fuel q edge s pre p
        (fun js => WhirProofRounds.authenticate ctx root round b js op)) o) :
    Matches edge.w o (extWord ctx round (cache run st q u) root b k)
      (responseAt q edge o op) := by
  intro l mem
  have auth := WhirProofRounds.auth run st q u (opened ok)
  rw [WhirMultiProof.ext_binding ⟨clean,fun ⟨_,_,_,h,no⟩ => no h⟩ auth l mem]
  rfl

theorem first {aux : WhirOodBinding.Auxiliary S R q g}
    {inst : WhirSharedPath.Instance} {op : WhirProofProgram.Base}
    {tab : WhirGroupSlots.Table} {stage : Stage 2} {out : Output 2}
    (eta : K) (clean : ¬ WhirMultiProof.Collision (cache run st q u))
    (setup : Passed u (history run q st u).2
      (WhirProofProgram.prepare inst.groups inst.commitments op.paths.length) tab)
    (ok : Passed u (history run q st u).2
      (roundProgram 0 fuel q aux.first s pre stage
        (fun js => WhirProofProgram.base inst.groups inst.commitments inst.maskRoot tab js op)) out) :
    Matches aux.first.w out (WhirSharedPath.sourceWord inst (cache run st q u) eta)
      (WhirProofLoop.startResponse q aux eta op out) := by
  intro l mem
  have auth := WhirProofProgram.base_ok run st q u setup (opened ok)
  exact WhirOpeningRows.mix_eq aux.first.w eta (challenges out.trace) _ _ l
    (extValue inst.maskClaim) ⟨fun _ _ h => h,fun _ => ⟨clean,fun ⟨_,_,_,h,no⟩ => no h⟩⟩
    (WhirAuxMask.opened ⟨clean,fun ⟨_,_,_,h,no⟩ => no h⟩) auth mem

open WhirRepresentative (Geometry Reached final step)
open WhirTrialCoverage (aux base w1 w2 w3 a3)
open WhirCausalTrace (prog)
open WhirForkVerifier (Wire inst stage)
open WhirAuxFork (Parent)
open WhirContinuation (Trace)
open WhirProofLoop (startResponse)

variable {n m : ℕ} (pr : Digest) [NeZero k] (pub : WhirForkPath.Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

def Chain (c : WhirMultiProof.Cache) (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k)
    (tr : Trace) (u : World) :=
  let cfg := aux pr pub z q
  Recovers cfg.first.toConfig p.proof.initial tr.first (base pub c a p o)
    (startResponse q cfg o.eta p.proof.firstPath tr.first) (cfg.second.src (w1 pub c p)) ∧
  Recovers cfg.second.toConfig p.proof.second tr.second (w1 pub c p)
    (responseAt q cfg.second tr.second p.proof.secondPath) (cfg.third.src (w2 pub c p)) ∧
  Recovers cfg.third.toConfig p.proof.third tr.third (w2 pub c p)
    (responseAt q cfg.third tr.third p.proof.thirdPath) (cfg.last.src (w3 pub c p)) ∧
  let last := a3 pr pub u c p tr
  Pulled (cfg.last.src last.word) last.alpha last.target

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ WhirCausalQueries.cost q g ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        Chain pr pub z q (final z pr pub q fuel init u) a p o tr u := by
  obtain ⟨e,sz,he⟩ := WhirCausalQueries.machine pr pub z q fuel init hq
  refine ⟨e,sz,?_⟩
  intro u out a p o tr hit
  obtain ⟨mid,tail⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  let start := prog pr pub z q fuel init
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) start q mid
  obtain ⟨r,hr,rest⟩ := split tail
  obtain ⟨s,hs,rest⟩ := split rest
  obtain ⟨t,ht,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨clean,⟨u0,u1,u2⟩,⟨f0,f1,f2,_⟩,t0,t1,t2,last⟩ := he u out a p o _ hit
  let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
  have m0 := first (step k) start (inst := i) (aux := aux pr pub z q)
    (op := p.proof.firstPath) o.eta clean acc.prepared hr
  exact ⟨recover hr f0 u0 t0 m0,
    recover hs f1 u1 t1 (middle (step k) start clean hs),
    recover ht f2 u2 t2 (middle (step k) start clean ht),last⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalPull
