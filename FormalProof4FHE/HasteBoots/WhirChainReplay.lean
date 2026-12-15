module
public import FormalProof4FHE.HasteBoots.WhirPreludeTrace
public import FormalProof4FHE.HasteBoots.WhirRoundChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirChainReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open ObservationReplay (Agrees)
open WhirPreludeTrace (pass)
open WhirForkExecution (Check Passed split returned)
open WhirProofRounds (Queries draw drawn)
open WhirOodBinding (Edge Root Config)
open WhirProofLoop (Word Stage Output roundProgram)
open WhirSharedSumcheck (State)
open WhirTrialBuilder (attempt)
open WhirFoldTransfer (Attempt valid)
open WhirRoundWitness (Certified)
open WhirCandidateLedger (Slot)
noncomputable section

variable {S R : Type} {q b k d t g fuel round : ℕ} {w v : World} {log : List Observation}
    {cfg : Config b k d t g} {a : Attempt b k} {i : Slot} {s : State K}

theorem redraw {tr : Transcript} {r : Queries}
    (ok : Passed w log (draw tr a.nonce g b t) r) (seed : a.seed = r.seed)
    (agree : Agrees (shared v) log) (h : Certified cfg a s w i) :
    Certified cfg a s v i := by
  obtain ⟨_,_,_,old,_⟩ := drawn ok
  obtain ⟨_,len,pow,new,_⟩ := drawn (pass ok agree)
  refine { h with valid := ?_ }
  obtain ⟨_,_,tested⟩ := h.valid
  unfold valid
  rw [seed,← new]
  rw [seed,← old] at tested
  exact ⟨len,pow,tested⟩

theorem middle {edge : Edge S R q b k d t g} {pre : Input}
    {p : Stage k} {o : Output k} {opening : List ℕ → Check Unit}
    {word : Word b k} {dst : Root d}
    (ok : Passed w log (roundProgram round fuel q edge s pre p opening) o)
    (agree : Agrees (shared v) log) (h : Certified cfg (attempt p o word dst) s w i) :
    Certified cfg (attempt p o word dst) s v i := by
  obtain ⟨_,_,rest⟩ := split ok
  obtain ⟨_,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨_,_,rest⟩ := split ex
  obtain ⟨_,dr,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  exact redraw dr rfl agree h

theorem last {tr : Transcript} {p : WhirProofRounds.Final} {ctx root : Digest}
    {omega sigma : K} {weight : ℕ → K} {alpha : Fin 1 → K} {c : WhirMultiProof.Cache}
    {lastCfg : Config 13 1 6 34 g}
    (ok : Passed w log (WhirProofRounds.finish tr p ctx root g omega alpha weight sigma) ())
    (agree : Agrees (shared v) log)
    (h : Certified lastCfg (WhirProofRounds.attempt w tr p ctx root c alpha) s w i) :
    Certified lastCfg (WhirProofRounds.attempt v tr p ctx root c alpha) s v i := by
  obtain ⟨r,dr,_⟩ := split ok
  have old := (drawn dr).1
  have new := (drawn (pass dr agree)).1
  have same : WhirProofRounds.attempt v tr p ctx root c alpha =
      WhirProofRounds.attempt w tr p ctx root c alpha := by
    unfold WhirProofRounds.attempt
    rw [← new,← old]
  rw [same]
  exact redraw dr old.symm agree h

open WhirRepresentative (Geometry empty)
open WhirForkVerifier (Wire stage inst)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirProofLoop (startResponse responseAt)
open WhirContinuation (Trace one two three)
open WhirSharedPath (initialState)
open WhirMultiProof (Cache)
open WhirTrialCoverage (aux base w1 w2 w3 a0 a1 a2 a3)
open WhirRoundWitness (Joined)
open WhirRoundChain (Chain)

variable {n m : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (z : Geometry g) (q fuel : ℕ)

abbrev Slots := Slot × Slot × Slot × Slot

/-- Retain the actual four list indices instead of choosing new ones on replay. -/
def At (u : World) (c : Cache) (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k) (r : Trace) (js : Slots) :=
  let cfg := aux pr pub z q
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let s0 := initialState i d o.beta o.eta
  let s1 := one cfg i d o.beta o.eta p.proof r.first
  let s2 := two cfg i d o.beta o.eta p.proof r.first r.second
  let s3 := three cfg i d o.beta o.eta p.proof r.first r.second r.third
  let (j0,j1,j2,j3) := js
  Certified cfg.first.toConfig (a0 pr pub z q c a p o r) s0 u j0 ∧
  Joined cfg.first.toConfig p.proof.initial r.first (base pub c a p o)
      (startResponse q cfg o.eta p.proof.firstPath r.first) (cfg.second.src (w1 pub c p)) j1 ∧
  Certified cfg.second.toConfig (a1 pr pub z q c p r) s1 u j1 ∧
  Joined cfg.second.toConfig p.proof.second r.second (w1 pub c p)
      (responseAt q cfg.second r.second p.proof.secondPath) (cfg.third.src (w2 pub c p)) j2 ∧
  Certified cfg.third.toConfig (a2 pr pub z q c p r) s2 u j2 ∧
  Joined cfg.third.toConfig p.proof.third r.third (w2 pub c p)
      (responseAt q cfg.third r.third p.proof.thirdPath) (cfg.last.src (w3 pub c p)) j3 ∧
  Certified cfg.last (a3 pr pub u c p r) s3 u j3

variable {a : Parent} {p : Wire k} {o : WhirForkVerifier.Output k} {r : Trace} {c : Cache}

theorem exists_iff : (∃ js, At pr pub z q w c a p o r js) ↔ Chain pr pub z q w c a p o r := by
  constructor
  · rintro ⟨⟨i,j,l,h⟩,cert⟩
    exact ⟨i,j,l,h,cert⟩
  · rintro ⟨i,j,l,h,cert⟩
    exact ⟨⟨i,j,l,h⟩,cert⟩

set_option maxHeartbeats 800000 in
theorem replay {js : Slots}
    (ok : Passed w log (WhirRepresentative.run pr pub q fuel (empty z) a p o) r)
    (agree : Agrees (shared v) log) (h : At pr pub z q w c a p o r js) :
    At pr pub z q v c a p o r js := by
  obtain ⟨_,hx,rest⟩ := split ok
  obtain ⟨_,hy,rest⟩ := split rest
  obtain ⟨_,hv,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,done,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨c0,l0,c1,l1,c2,l2,c3⟩ := h
  exact ⟨middle hx agree c0,l0,middle hy agree c1,l1,middle hv agree c2,l2,last done agree c3⟩

end
end FormalProof4FHE.HasteBoots.WhirChainReplay
