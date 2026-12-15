module
public import FormalProof4FHE.HasteBoots.WhirRoundChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalExtraction
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkExecution (Check split)
open WhirSharedSumcheck (etaTag)
open WhirRepresentative (Geometry Reached final step)
open WhirTrialCoverage (aux)
open WhirForkVerifier (Wire Output stage inst)
open WhirAuxFork (Parent)
open WhirContinuation (Trace markers)
open WhirCausalTrace (prog selectors Ready)
open WhirSharedPath (sourceWord)
open WhirCacheAgreement (oldAt)
noncomputable section

variable {g n m k : ℕ} (pr : Digest) [NeZero k] (pub : WhirForkPath.Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

variable {w : World} {a : Parent} {p : Wire k} {o : Output k} {r : Trace}

theorem oldWord (hit : Reached z pr pub q fuel init w a p o r)
    (good : Ready pr pub z q fuel init w) :
    let old := oldAt (step k) (prog pr pub z q fuel init) q pr etaTag o.preEta w
    let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
    sourceWord i old o.eta = sourceWord i (final z pr pub q fuel init w) o.eta := by
  intro old i
  let st := prog pr pub z q fuel init
  obtain ⟨mid,_⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) st q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) st q mid
  have last := acc.path.fourth
  rw [acc.key,acc.eta,acc.post] at last
  let x := WhirRowSearch.streamKey pr etaTag o.preEta
  have sub : o.preEta <+: x := by
    unfold x
    rw [WhirAuxFork.prefix_key]
    exact List.prefix_append _ _
  have seen := (WhirGamma.completed_observed (step k) st pr q last).1
  obtain ⟨parent,word⟩ := (WhirCausalTrace.frozen pr pub z q fuel init hit good x seen).1 sub
  have off : WhirInitialReplay.offset pr pub = o.preEta.length := by
    rw [WhirInitialReplay.offset,← len,(WhirGateLoop.receipt last).1,Nat.add_sub_cancel]
  have mask : (selectors pr pub).mask x = p.root := by
    simp only [selectors]
    rw [off,← List.prefix_iff_eq_take.mp sub,← acc.key,acc.framed,
      WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_root]
    rfl
  change WhirForkCache.select pr x old = a at parent
  change (WhirKeyCache.decode pr pub.ctx (selectors pr pub) x old).base = _ at word
  simp only [WhirKeyCache.decode,parent,mask] at word
  exact congrFun word o.eta


def cost (g : ℕ) := 1 / (2 : ENNReal)^369 + 1 / 2^(67+g)

def scaled (q g : ℕ) := 1 / (2 : ENNReal)^369 + WhirRoundChain.price q g

theorem scaled_le (q g : ℕ) : scaled q g ≤ cost g :=
  add_le_add le_rfl (min_le_left _ _)

theorem priced (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ scaled q g ∧
      ∀ u ∉ exc, ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        let st := prog pr pub z q fuel init
        let old := oldAt (step k) st q pr etaTag o.preEta u
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        WhirForkPath.Evidence (step k) st q (markers (k := k) pub.ctx) u (aux pr pub z q)
          i old d o.beta o.eta ∧
        ∃ r, Reached z pr pub q fuel init u a p o r ∧
          WhirRoundChain.Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨f,sf,hf⟩ := WhirRoundChain.accepted_priced pr pub z q fuel init hq
  let bad := {u | ¬ Ready pr pub z q fuel init u}
  refine ⟨bad ∪ f,(measure_union_le _ _).trans (add_le_add
    (WhirCausalTrace.ready pr pub z q fuel init hq) sf),?_⟩
  intro u outside a p o accepted st old d i
  simp only [bad,Set.mem_ofPred_eq,Set.mem_union,not_or,not_not] at outside
  obtain ⟨good,free⟩ := outside
  obtain ⟨tr,hit,chain⟩ := hf u free a p o accepted
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  refine ⟨?_,tr,hit,chain⟩
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a p (step k) st q mid
  obtain ⟨_,hx,_⟩ := split rest
  have group := (WhirProofProgram.base_ok (step k) st q u h.prepared
    (WhirCausalPull.opened hx)).group
  refine Or.inr ⟨?_,_,_,_,group⟩
  have eq : sourceWord i old o.eta = sourceWord i (final z pr pub q fuel init u) o.eta :=
    oldWord pr pub z q fuel init hit good
  rw [eq]
  obtain ⟨j,_,_,_,cert,_⟩ := chain
  exact ⟨j,cert.nearby,cert.correct⟩

theorem detailed (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ cost g ∧
      ∀ u ∉ exc, ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        let st := prog pr pub z q fuel init
        let old := oldAt (step k) st q pr etaTag o.preEta u
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        WhirForkPath.Evidence (step k) st q (markers (k := k) pub.ctx) u (aux pr pub z q)
          i old d o.beta o.eta ∧
        ∃ r, Reached z pr pub q fuel init u a p o r ∧
          WhirRoundChain.Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨e,se,he⟩ := priced pr pub z q fuel init hq
  exact ⟨e,se.trans (scaled_le q g),he⟩

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ cost g ∧
      ∀ u ∉ exc, ∀ a p o, WhirRepresentative.Accepted z pr pub q fuel init u a p o →
        let st := prog pr pub z q fuel init
        let old := oldAt (step k) st q pr etaTag o.preEta u
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        WhirForkPath.Evidence (step k) st q (markers (k := k) pub.ctx) u (aux pr pub z q)
          i old d o.beta o.eta := by
  obtain ⟨e,se,he⟩ := detailed pr pub z q fuel init hq
  exact ⟨e,se,fun u hu a p o hit => (he u hu a p o hit).1⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalExtraction
