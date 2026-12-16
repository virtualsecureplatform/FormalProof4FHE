module
public import FormalProof4FHE.HasteBoots.WhirRoundWitness

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundChain
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirRepresentative (Geometry Reached final step)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkExecution (Check split returned)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirProofLoop (startResponse responseAt)
open WhirContinuation (Trace one two three)
open WhirSharedPath (initialState)
open WhirSharedSumcheck (State)
open WhirMultiProof (Cache)
open WhirTrialCoverage (aux base w1 w2 w3 a0 a1 a2 a3)
open WhirRoundWitness (Certified Joined certify transfer)
open WhirCausalTrace (prog)
open WhirCausalBack (Safe)
noncomputable section

variable {n m k g : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

/-- Each intermediate list slot is shared by the preceding target
and the source recovered from the next round's passing blocks. -/
def Chain (u : World) (c : Cache) (a : Parent) (p : Wire k) (o : Output k) (r : Trace) :=
  let cfg := aux pr pub z q
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  let s0 := initialState i d o.beta o.eta
  let s1 := one cfg i d o.beta o.eta p.proof r.first
  let s2 := two cfg i d o.beta o.eta p.proof r.first r.second
  let s3 := three cfg i d o.beta o.eta p.proof r.first r.second r.third
  ∃ j0 j1 j2 j3,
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

/-- Keep the command-dependent query loss until the final numerical check. -/
def price (q g : ℕ) :=
  min (1 / (2 : ENNReal)^(67+g)) (WhirCausalQueries.cost q g + 1 / 2^163)

/-- Numerical bounds on the joint event for three distinct-input caps. -/
theorem ranked_prices (grind : g = 17 ∨ g = 18) :
    price 4 g ≤ 1 / 2^128 ∧ price (2^17) g ≤ 1 / 2^113 ∧ price (2^33) g ≤ 1 / 2^97 := by
  refine ⟨(min_le_right _ _).trans (WhirCausalSafety.combined_of_rat 4 2 128 le_rfl ?_),
    (min_le_right _ _).trans (WhirCausalSafety.combined_of_rat _ 17 113 le_rfl ?_),
    (min_le_right _ _).trans (WhirCausalSafety.combined_of_rat _ 33 97 le_rfl ?_)⟩
  all_goals rcases grind with rfl | rfl <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem machine_ranked (limit : ℕ) (hl : limit ≤ q) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ price limit g ∧
      ∀ u ∉ exc, WhirCausalQueries.Within pr pub z q fuel init limit u →
        ∀ a p o r, Reached z pr pub q fuel init u a p o r →
        Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := WhirCausalQueries.detailed_ranked pr pub z q fuel init limit hq
  obtain ⟨f,sf,hf⟩ := WhirCausalSafety.safe pr pub z q fuel init hq
  refine ⟨e ∪ f,(measure_union_le _ _).trans
    ((add_le_add se (sf.trans (WhirCausalSafety.numeric q hq))).trans
      (le_min (WhirCausalSafety.combined limit z.grind (hl.trans hq)) le_rfl)),?_⟩
  intro u outside small a p o r hit
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  let st := prog pr pub z q fuel init
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) st q mid
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨l,hl,rest⟩ := split rest
  obtain ⟨_,done,ret⟩ := split rest
  obtain rfl := returned ret
  let tr : Trace := ⟨x,y,v,l⟩
  let cfg := aux pr pub z q
  let c := final z pr pub q fuel init u
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  obtain ⟨⟨clean,⟨u0,u1,u2⟩,⟨f0,f1,f2,f3⟩,t0,t1,t2,_⟩,valid,enough⟩ :=
    he u (fun h => outside (.inl h)) small a p o tr hit
  obtain ⟨a0',g0,a1',g1,a2',g2,a3'⟩ := hf u (fun h => outside (.inr h)) a p o tr hit
  have correct := WhirCausalBack.correct cfg i d o.beta o.eta p.proof tr done
  have sz1 : (one cfg i d o.beta o.eta p.proof x).size = 2^(10+3) := by
    simp only [one,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,initialState]
    norm_num
  have sz2 : (two cfg i d o.beta o.eta p.proof x y).size = 2^(7+3) := by
    simp only [two,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,sz1]
    norm_num
  have sz3 : (three cfg i d o.beta o.eta p.proof x y v).size = 2^(6+1) := by
    simp only [three,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,sz2]
    norm_num
  obtain ⟨j3,c3⟩ := certify cfg.last (a3 pr pub u c p tr)
    (s := three cfg i d o.beta o.eta p.proof x y v) hl rfl sz3 a3' f3 valid enough correct
  obtain ⟨link2,j2,c2⟩ := transfer hv sz2 a2' g2 f2 u2 t2
    (WhirCausalPull.middle (step k) st clean hv) (i := j3) c3.nearby c3.correct
  obtain ⟨link1,j1,c1⟩ := transfer hy sz1 a1' g1 f1 u1 t1
    (WhirCausalPull.middle (step k) st clean hy) (i := j2) c2.nearby c2.correct
  have auth := WhirCausalPull.first (step k) st (inst := i) (aux := cfg)
    (op := p.proof.firstPath) o.eta clean acc.prepared hx
  obtain ⟨link0,j0,c0⟩ := transfer hx rfl a0' g0 f0 u0 t0 auth (i := j1) c1.nearby c1.correct
  exact ⟨j0,j1,j2,j3,c0,link0,c1,link1,c2,link2,c3⟩

theorem accepted_ranked (limit : ℕ) (hl : limit ≤ q) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ price limit g ∧
      ∀ u ∉ exc, WhirCausalQueries.Within pr pub z q fuel init limit u →
        ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        ∃ r, Reached z pr pub q fuel init u a p o r ∧
          Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := machine_ranked pr pub z q fuel init limit hl hq
  refine ⟨e,se,?_⟩
  intro u outside small a p o ok
  let after := fun a p o => WhirForkExecution.next
    (WhirRepresentative.run pr pub q fuel (WhirRepresentative.empty z) a p o)
    fun _ => .pure (some ())
  obtain ⟨_,_,tail⟩ := WhirForkVerifier.segment pr pub q init fuel after u a p o ok
  obtain ⟨r,run,_⟩ := split tail
  have hit : Reached z pr pub q fuel init u a p o r := ⟨ok,run.1⟩
  exact ⟨r,hit,he u outside small a p o r hit⟩

theorem machine_priced (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ price q g ∧
      ∀ u ∉ exc, ∀ a p o r, Reached z pr pub q fuel init u a p o r →
        Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := machine_ranked pr pub z q fuel init q le_rfl hq
  exact ⟨e,se,fun u out => he u out (WhirCausalQueries.within_all pr pub z q fuel init u)⟩

theorem accepted_priced (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ price q g ∧
      ∀ u ∉ exc, ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        ∃ r, Reached z pr pub q fuel init u a p o r ∧
          Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := accepted_ranked pr pub z q fuel init q le_rfl hq
  exact ⟨e,se,fun u out => he u out (WhirCausalQueries.within_all pr pub z q fuel init u)⟩

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^(67+g) ∧
      ∀ u ∉ exc, ∀ a p o r, Reached z pr pub q fuel init u a p o r →
        Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := machine_priced pr pub z q fuel init hq
  exact ⟨e,se.trans (min_le_left _ _),he⟩

theorem accepted (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^(67+g) ∧
      ∀ u ∉ exc, ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        ∃ r, Reached z pr pub q fuel init u a p o r ∧
          Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := accepted_priced pr pub z q fuel init hq
  exact ⟨e,se.trans (min_le_left _ _),he⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundChain
