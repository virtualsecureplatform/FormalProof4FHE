module
public import FormalProof4FHE.HasteBoots.WhirForkVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBindingOrder
open InputIndexedOracle NativeTranscript
open WhirForkExecution (Passed Check next scalar returned)
open WhirForkVerifier (Wire Output verify)
open WhirSharedMachine (shared)
open WhirSharedSumcheck (etaTag)
open NativeRootMessage (Digest)
noncomputable section

def trace {A : Type} (w : World) (p : Check A) :=
  (OracleProgram.run p (shared w)).run.2

variable {w : World} {log : List Observation}

theorem ordered {A B : Type} {p : Check A} {f : A → Check B} {b : B}
    (h : Passed w log (next p f) b) :
    ∃ a, Passed w log p a ∧ Passed w log (f a) b ∧
      trace w (next p f) = trace w p ++ trace w (f a) := by
  obtain ⟨a,hp,hf⟩ := WhirForkExecution.split h
  refine ⟨a,hp,hf,?_⟩
  simp only [trace,next,OracleProgram.run_bind,ObservationReplay.run_bind,hp.1]

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : WhirForkPath.Public n m k)
  (a : WhirAuxFork.Parent) (p : Wire k) (fuel : ℕ)

/-- The verifier's own eta draw follows the complete binding transcript.
An earlier query by the prelude may already have exposed the same key. -/
theorem before_eta {o : Output k} (ok : Passed w log (verify pr pub a p fuel) o) :
    let setup := WhirProofProgram.prepare p.groups (WhirForkCache.commits pub.ctx a)
      p.proof.firstPath.paths.length
    let draw := scalar pr fuel etaTag o.preEta
    ∃ earlier, trace w (verify pr pub a p fuel) = earlier ++ trace w setup ++ trace w draw ∧
      Passed w (earlier ++ trace w setup) setup o.table ∧
      Passed w (trace w draw) draw (o.post,o.eta) := by
  obtain ⟨first,_,h,e₁⟩ := ordered ok
  obtain ⟨lin,_,h,e₂⟩ := ordered h
  obtain ⟨b,_,h,e₃⟩ := ordered h
  obtain ⟨fold,_,h,e₄⟩ := ordered h
  obtain ⟨beta,_,h,e₅⟩ := ordered h
  obtain ⟨table,hp,h,e₆⟩ := ordered h
  obtain ⟨eta,he,h,e₇⟩ := ordered h
  obtain rfl := returned h
  intro setup draw
  refine ⟨trace w (WhirForkVerifier.beginChild pr a) ++
    trace w (scalar pr fuel WhirAuxBatch.linTag (first.input ++ WhirAuxWire.multFrame p.mult)) ++
    trace w (WhirForkExecution.gate pr fuel p.gates lin.1) ++
    trace w (scalar pr fuel WhirAuxBatch.foldTag b.1) ++
    trace w (scalar pr fuel WhirAuxBatch.betaTag (fold.1 ++ WhirAuxWire.crossFrame p.cross)),?_,⟨hp.1,List.sublist_append_right _ _⟩,he.1,List.Sublist.refl _⟩
  unfold verify
  rw [e₁,e₂,e₃,e₄,e₅,e₆,e₇]
  have nilTrace {A : Type} (x : A) : trace w (.pure (some x)) = [] := rfl
  simp only [nilTrace,List.append_nil,List.append_assoc,setup,draw]

open WhirSharedMachine (history exposed)
open WhirGroupSlots (Accepted Matches)
open WhirForkVerifier (pipeline Result)

def snapshot (u : World) (l : List Observation) : WhirMultiProof.Cache :=
  fun x => if l.any (exposed x) then some (block u x 0 64) else none

theorem validated {d : WhirGroupSlots.Info} {c : WhirCacheAgreement.Commitments}
    {count : ℕ} {t : WhirGroupSlots.Table}
    (ok : Passed w log (WhirProofProgram.prepare d c count) t) :
    Accepted d t ∧ count = t.keys.length ∧ ∀ i, Matches d c (snapshot w log) i := by
  let prog := WhirProofProgram.prepare d c count
  obtain ⟨q,eq⟩ := OracleProgramMachine.complete prog (shared w)
  change history OracleProgramMachine.step q prog w = _ at eq
  have sub : (history OracleProgramMachine.step q prog w).2.Sublist log := by
    rw [eq]
    exact ok.2
  obtain ⟨full,size,roots⟩ := WhirProofProgram.prepare_ok OracleProgramMachine.step prog q w
    (d := d) (c := c) (t := t) (count := count) ⟨ok.1,by rw [eq]⟩
  refine ⟨full,size,fun i => ?_⟩
  have root := roots i
  unfold Matches at root ⊢
  split at root
  next h => rw [ite_eq_left h]; exact root
  next h =>
    rw [ite_eq_right h]
    obtain ⟨seen,digest⟩ := (WhirMerkleCache.cache_eq _ _ _ _ _ _).mp root
    obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp seen
    unfold snapshot
    rw [ite_eq_left (List.any_eq_true.mpr ⟨x,sub.subset mem,hit⟩),digest]

variable (before : Check (WhirAuxFork.Parent × Wire k))
    (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)

theorem machine (q : ℕ) (o : Output k)
    (done : (history OracleProgramMachine.step q (pipeline pr pub before fuel after) w).1 =
      .inr (some (a,p,o))) :
    let c := WhirForkCache.commits pub.ctx a
    let draw := scalar pr fuel etaTag o.preEta
    ∃ preLog, (history OracleProgramMachine.step q (pipeline pr pub before fuel after) w).2 =
        preLog ++ trace w draw ++ trace w (after a p o) ∧
      Accepted p.groups o.table ∧ p.proof.firstPath.paths.length = o.table.keys.length ∧
      (∀ i, Matches p.groups c (snapshot w preLog) i) ∧
      Passed w (trace w draw) draw (o.post,o.eta) := by
  let prog := pipeline pr pub before fuel after
  have logEq : (history OracleProgramMachine.step q prog w).2 = trace w prog := by
    change (history OracleProgramMachine.step q prog w).1 = _ at done
    rw [history,OracleProgramMachine.take_program] at done ⊢
    have eq := congrArg (fun x => (OracleProgram.run x (shared w)).run)
      (NativeProgramPrefix.take_resume q prog)
    rw [OracleProgram.run_bind,ObservationReplay.run_bind,done] at eq
    simp only [NativeProgramPrefix.resume,OracleProgram.run,CanonicalTranscriptSampler.run_pure,
      List.append_nil] at eq
    exact congrArg Prod.snd eq
  obtain ⟨⟨u,v⟩,_,h,e₁⟩ := ordered (WhirForkVerifier.completed q _ w _ done)
  obtain ⟨res,middle,h,e₂⟩ := ordered h
  obtain ⟨⟨⟩,_,h,e₃⟩ := ordered h
  have eq : (u,v,res) = (a,p,o) := returned h
  obtain ⟨rfl,rfl,rfl⟩ := (show u = a ∧ v = p ∧ res = o from by simpa only [Prod.mk.injEq] using eq)
  obtain ⟨earlier,order,hp,he⟩ := before_eta pr pub u v fuel middle
  intro c draw
  let setup := WhirProofProgram.prepare v.groups c v.proof.firstPath.paths.length
  let front := earlier ++ trace w setup
  have valid := validated (log := trace w before ++ front)
    (d := v.groups) (c := c) (t := res.table) (count := v.proof.firstPath.paths.length)
    (w := w) ⟨hp.1,hp.2.trans (List.sublist_append_right _ _)⟩
  refine ⟨trace w before ++ front,?_,valid.1,valid.2.1,valid.2.2,he⟩
  change (history OracleProgramMachine.step q prog w).2 = _
  rw [logEq]
  unfold prog pipeline
  rw [e₁,e₂,e₃,order]
  have nilTrace {A : Type} (x : A) : trace w (.pure (some x)) = [] := rfl
  simp only [nilTrace,List.append_nil,List.append_assoc,front,setup,draw,c]
end
end FormalProof4FHE.HasteBoots.WhirBindingOrder
