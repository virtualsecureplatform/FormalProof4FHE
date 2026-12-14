module
public import FormalProof4FHE.HasteBoots.WhirCausalPull

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalBack
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (Word Stage Output roundProgram challenges update execute advance Record shift)
open WhirForkExecution (Check Passed split returned)
open WhirSharedSumcheck (State folds dot backward shift_back)
open WhirOodBinding (Edge Root Pulled Holds put row canonical)
open WhirAuxLinear (trap)
open WhirPublicRounds (Poly values)
open WhirCausalPull (Recovers)
noncomputable section

variable {S R : Type} {q b k d t g round fuel j : ℕ} {u : World} {log : List Observation}
    {edge : Edge S R q b k d t g} {s : State K} {pre : Input} {pr : Digest}
    {p : Stage k} {o : Output k} {opening : List ℕ → Check Unit}

def Clean : (h : ℕ) → (Fin h → Poly) → Record h → State K → Prop
  | 0, _, _, _ => True
  | h+1, msg, out, st =>
    ¬ trap (st.gap (values (msg 0))) (out 0).2 ∧
      Clean h (Fin.tail msg) (Fin.tail out) (st.next (values (msg 0)) (out 0).2)

theorem shape (msg : Fin k → Poly) (out : Record k) (st : State K) (a : ℕ → K) :
    let e := advance k msg out st
    e.size = st.size / 2^k ∧ e.weight = folds (List.ofFn (challenges out)) st.weight ∧
      advance k msg out (put st a) = put e (folds (List.ofFn (challenges out)) a) := by
  induction k generalizing st a with
  | zero => simp [advance,folds]
  | succ k ih =>
    have h := ih (Fin.tail msg) (Fin.tail out) (st.next (values (msg 0)) (out 0).2)
      (WhirSharedSumcheck.fold a (out 0).2)
    rw [List.ofFn_succ,folds,advance,advance]
    exact ⟨h.1.trans (by simp only [State.next,Nat.div_div_eq_div_mul,pow_succ']),h.2⟩

theorem reverse {msg : Fin k → Poly} {out : Record k}
    (h : Passed u log (execute pr round fuel k msg j pre s.sigma) out)
    (size : s.size = 2^(d+k)) (safe : Clean k msg out s)
    (ok : (advance k msg out s).Correct) : s.Correct := by
  induction k generalizing j pre s with
  | zero => exact ok
  | succ k ih =>
    rw [execute] at h
    obtain ⟨eq,rest⟩ := WhirProofProgram.ensured u h
    obtain ⟨x,_,rest⟩ := split rest
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    rw [Clean] at safe
    rw [advance] at ok
    simp only [Fin.cons_zero,Fin.tail_cons] at safe ok
    rw [← Nat.add_assoc,pow_succ] at size
    refine backward s _ x.2 (by rw [size]; omega) eq safe.1
      (ih (s := s.next (values (msg 0)) x.2) tail ?_ safe.2 ok)
    simp [State.next,size]

def Alphas (src : Root (d+k)) (msg : Fin k → Poly) (out : Record k) (st : State K) :=
  ∀ i, src.near (row src i) → Clean k msg out (put st (row src i))

theorem block {src : Root (d+k)} {msg : Fin k → Poly} {out : Record k} {target : ℕ → K}
    (h : Passed u log (execute pr round fuel k msg j pre s.sigma) out)
    (size : s.size = 2^(d+k)) (safe : Alphas src msg out s)
    (pull : Pulled src (challenges out) target)
    (ok : (put (advance k msg out s) target).Correct) : Holds src s := by
  obtain ⟨i,near,eq⟩ := canonical pull
  refine ⟨i,near,reverse (d := d) (s := put s (row src i)) h size (safe i near) ?_⟩
  obtain ⟨len,_,same⟩ := shape msg out s (row src i)
  rw [size,pow_add,Nat.mul_div_cancel _ (by positivity)] at len
  rw [same]
  let e := advance k msg out s
  change dot e.size _ e.weight = e.sigma
  change dot e.size target e.weight = e.sigma at ok
  rw [← ok,dot,dot,show e.size = 2^d from len]
  exact Finset.sum_congr rfl (fun l hl => by rw [eq l (Finset.mem_range.mp hl)]; rfl)

def Gammas (cfg : WhirOodBinding.Config b k d t g) (dst : Root d) (stage : Stage k)
    (out : Output k) (response : Fin (2^b) → K) (st : State K) :=
  let e := advance k stage.checks out.trace st
  ∀ i, dst.near (row dst i) →
    ¬ trap (update cfg.w b k d t stage.msg out.reply response (put e (row dst i))).gaps out.reply.gamma

theorem transport {dst : Root d} {word : Word b k} {response : Fin (2^b) → K}
    (ok : Passed u log (roundProgram round fuel q edge s pre p opening) o)
    (size : s.size = 2^(d+k)) (alpha : Alphas (edge.src word) p.checks o.trace s)
    (gamma : Gammas edge.toConfig dst p o response s)
    (pull : Recovers edge.toConfig p o word response dst)
    (held : Holds dst ((shift q edge s p o response).next o.reply.gamma)) :
    Holds (edge.src word) s := by
  obtain ⟨i,near,correct⟩ := held
  obtain ⟨base,points⟩ := shift_back _ _ (gamma i near) correct
  have len := (shape p.checks o.trace s (row dst i)).1
  rw [size,pow_add,Nat.mul_div_cancel _ (by positivity)] at len
  have pulled := pull (put (advance k p.checks o.trace s) (row dst i)) len near points
  exact block (s := s) (WhirCausalMachine.messages ok).1 size alpha pulled base

theorem weight (cfg : Edge S R q b k d t g) (st : State K)
    (stage : Stage k) (out : Output k) (response : Fin (2^b) → K) :
    ((shift q cfg st stage out response).next out.reply.gamma).weight =
      (WhirProofLoop.saved q cfg st stage out response).apply d
        (folds (List.ofFn (challenges out.trace)) st.weight) := by
  rw [WhirFinalWeights.next,← (shape stage.checks out.trace st 0).2.1]
  rfl

open WhirContinuation (one two three finalWeights Trace)
open WhirSharedPath (initialState Instance)
open WhirProofLoop (Proof startResponse responseAt saved)
open WhirProofRounds (finish target)
open WhirOodBinding (Auxiliary)
open WhirBatchBridge (Data)

variable (cfg : Auxiliary S R q g) (inst : Instance) (data : Data) (beta eta : K)
    (proof : Proof) (tr : Trace)

def terminal := advance 1 proof.terminal tr.last
    (three cfg inst data beta eta proof tr.first tr.second tr.third)

theorem correct {transcript : Transcript} {ctx root : Digest} {omega : K} {alpha : Fin 1 → K}
    (ok : Passed u log (finish transcript proof.final ctx root g omega alpha
      (finalWeights cfg inst data beta eta proof tr.first tr.second tr.third tr.last)
      (terminal cfg inst data beta eta proof tr).sigma) ()) :
    (put (terminal cfg inst data beta eta proof tr) (target proof.final)).Correct := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  have checked := (WhirProofProgram.ensured u rest).1
  rw [WhirProofRounds.accumulated] at checked
  unfold finalWeights at checked
  refine WhirFinalWeights.accepted _ _ _ _ _ _ _ _ _ (List.length_ofFn ..)
    (List.length_ofFn ..) (List.length_ofFn ..) (List.length_ofFn ..) _ ?_ ?_ checked
  · unfold terminal
    rw [(shape _ _ _ 0).2.1,three,weight,two,weight,one,weight]
    rfl
  · simp only [terminal,three,two,one,shift,update,WhirSharedSumcheck.Shift.next,advance,
      State.next,initialState]
    norm_num

open WhirRepresentative (Geometry Reached final)
open WhirTrialCoverage (aux base w1 w2 w3)
open WhirForkVerifier (Wire stage)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirMultiProof (Cache)

variable {n m : ℕ} (profile : Digest) [NeZero k] (pub : Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

def Safe (c : Cache) (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k) (r : Trace) :=
  let cfg := aux profile pub z q
  let data := stage pub a p o.batch o.lin o.fold
  let i := WhirForkVerifier.inst pub a p data o.beta
  let s0 := initialState i data o.beta o.eta
  let s1 := one cfg i data o.beta o.eta p.proof r.first
  let s2 := two cfg i data o.beta o.eta p.proof r.first r.second
  let s3 := three cfg i data o.beta o.eta p.proof r.first r.second r.third
  let d1 := cfg.second.src (w1 pub c p)
  let d2 := cfg.third.src (w2 pub c p)
  let d3 := cfg.last.src (w3 pub c p)
  Alphas (cfg.first.src (base pub c a p o)) p.proof.initial.checks r.first.trace s0 ∧
  Gammas cfg.first.toConfig d1 p.proof.initial r.first
    (startResponse q cfg o.eta p.proof.firstPath r.first) s0 ∧
  Alphas d1 p.proof.second.checks r.second.trace s1 ∧
  Gammas cfg.second.toConfig d2 p.proof.second r.second
    (responseAt q cfg.second r.second p.proof.secondPath) s1 ∧
  Alphas d2 p.proof.third.checks r.third.trace s2 ∧
  Gammas cfg.third.toConfig d3 p.proof.third r.third
    (responseAt q cfg.third r.third p.proof.thirdPath) s2 ∧
  Alphas d3 p.proof.terminal r.last s3

def Initial (c : Cache) (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k) :=
  let data := stage pub a p o.batch o.lin o.fold
  let i := WhirForkVerifier.inst pub a p data o.beta
  Holds ((aux profile pub z q).first.src (base pub c a p o))
    (initialState i data o.beta o.eta)

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ WhirCausalQueries.cost q g ∧
      ∀ u ∉ exc, ∀ a p o r, Reached z profile pub q fuel init u a p o r →
        let c := final z profile pub q fuel init u
        Safe profile pub z q c a p o r → Initial profile pub z q c a p o := by
  obtain ⟨e,sz,he⟩ := WhirCausalPull.machine profile pub z q fuel init hq
  refine ⟨e,sz,?_⟩
  intro w hw a p o r hit c safe
  obtain ⟨_,rest⟩ := WhirCausalTrace.parts profile pub z q fuel init hit
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨l,hl,rest⟩ := split rest
  obtain ⟨_,done,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨a0,g0,a1,g1,a2,g2,a3⟩ := safe
  obtain ⟨p0,p1,p2,p3⟩ := he w hw a p o _ hit
  let data := stage pub a p o.batch o.lin o.fold
  let i := WhirForkVerifier.inst pub a p data o.beta
  let cfg := aux profile pub z q
  have last := correct cfg i data o.beta o.eta p.proof ⟨x,y,v,l⟩ done
  refine transport hx rfl a0 g0 p0 (transport hy ?_ a1 g1 p1
    (transport hv ?_ a2 g2 p2 (block (s := three cfg i data o.beta o.eta p.proof x y v)
      hl ?_ a3 p3 last)))
  all_goals
    simp only [three,two,one,shift,update,WhirSharedSumcheck.Shift.next,advance,
      State.next,initialState]
    norm_num

end
end FormalProof4FHE.HasteBoots.WhirCausalBack
