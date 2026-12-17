module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteInputs

@[expose] public section
/-! Extract the proof body and prove that the generated wire uses the registered multiplicities. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteBody
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirMultiplicity (Body Lookup)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirHonestLoop (Run parts done)
open WhirHonestCompiled (spec)
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestCompleteBinding (Space Envelope)
open WhirHonestCompletePacket (proof parent)
noncomputable section

def body {k : ℕ} (f : Wire k) : Body k :=
  ⟨f.gates,f.cross,f.groups,f.flags,f.root,f.mask,f.proof⟩

theorem masked {n m k : ℕ} [NeZero k] (pr ctx : Digest) (l : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (w : World) (omega : K) (v : ℕ → K) {log : List Observation} {f : Wire k} {o : Output k}
    (h : Run w (WhirHonestMasked.generate pr ctx l p a b d seed fuel w omega v) (f,o) log) :
    f.mult = (l p).claims := by
  unfold WhirHonestMasked.generate at h
  obtain ⟨_,_,_,_,t1,_⟩ := parts h
  obtain ⟨_,_,_,_,t2,_⟩ := parts t1
  obtain ⟨_,_,_,_,t3,_⟩ := parts t2
  obtain ⟨_,_,_,_,t4,_⟩ := parts t3
  obtain ⟨_,_,_,_,t5,_⟩ := parts t4
  obtain ⟨_,_,_,_,t6,_⟩ := parts t5
  obtain ⟨_,_,_,_,t7,_⟩ := parts t6
  obtain ⟨eq,_⟩ := done t7
  exact congrArg (fun t => t.1.mult) eq.symm

theorem claims (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
    (h : WhirHonestHeader.Header) (l : WhirHonestLayout.Layout) (a b d : Memory) (v : ℕ → K)
    (w : World) (f : Wire p.base.k) (gen : proof p t s e h l a b d v w = some f) :
    f.mult = (spec (WhirHonestCompleteBinding.compiled p t s) (parent p t s e h l a b d w)).claims := by
  let _ := (WhirHonestCompleteBinding.compiled p t s).nz
  unfold proof at gen
  obtain ⟨ns,_,tail⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨out,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
  change some out.1 = some f at eq
  cases Option.some.inj eq
  simp only [WhirHonestProver.generate,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨fo,hp,_,_,rfl⟩ := ok
  have run := WhirHonestPrefix.trace w _ _ hp
  unfold WhirHonestProver.throughEta at run
  exact masked _ _ _ _ _ _ _ _ _ _ _ _ (f := fo.1) (o := fo.2) run

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteBody
