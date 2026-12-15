module
public import FormalProof4FHE.HasteBoots.WhirForkCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirForkBridge
open WhirAuxFork (Parent child Observed)
open WhirForkCache (Bound commits select)
open WhirCacheAgreement (All oldAt)
open WhirGoldFour (K)
open WhirPriorScalars (Ready View Request)
open WhirSharedMachine (history shared)
open WhirMultiProof (Cache mixed)
open WhirBatchBridge (packet table Data Mask same budget)
open WhirEtaBase (Extraction cross)
open WhirOodBinding (Config Auxiliary Chain)
open WhirAuxBatch (betaTag)
open WhirSharedSumcheck (etaTag)
open WhirLedgerCandidates (anyPair pair_count exclude cost)
open WhirOtp (Memory)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r s g : ℕ} (pr ctx : Digest)

theorem charge (cfg : Config 15 2 13 106 g) (tag : Input) (plan : Fin r → Request)
    (test : Parent → Input → View r → Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ a p v b c, (univ.filter (test a p v b c)).card ≤ k) :
    ∃ exc : Set World, law exc ≤ cost q k ∧ ∀ u ∉ exc, Bound pr ctx step start q u →
      ∀ a, Observed pr a u step start q → ∀ pre post z, (child pr a u).input <+: pre →
      WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
      ∀ v, Ready pr pre plan u v →
      ∀ old, All (commits ctx a) old (WhirMerkleCache.cache step start q u) →
      ∀ (d : Data) b (m : Mask) (e : Extraction ((packet (commits ctx a) old d b m).frame cfg)),
        ¬ test a pre v (e.base 0) (e.base 3) z := by
  let tab := fun a old => table cfg (commits ctx a) old ⟨0,0⟩
  obtain ⟨e,sz,h⟩ := WhirStoppedCache.charge step start q pr tag plan
    (fun pre old v => let a := select pr pre old
                      anyPair 3 (tab a old) (test a pre v)) (2^33*k)
    (fun pre old v => pair_count 3 _ _ _ (small _ pre v))
  refine ⟨e,sz.trans (le_add_right le_rfl),?_⟩
  intro u out bound a obs pre post z pref done v ready old held d b m ext
  obtain ⟨eq,top⟩ := bound a obs pre tag post z pref done
  have clean := h u out pre post z done v ready
  change ¬ anyPair 3 (tab (select pr pre (oldAt step start q pr tag pre u)) _)
    (test (select pr pre (oldAt step start q pr tag pre u)) pre v) z at clean
  rw [eq] at clean
  have good := same cfg top held d b m
  exact exclude ⟨good.domain,good.words⟩ ext clean

/-- Both verification paths lead to the same initial row predicate. -/
def Certified (aux : Auxiliary S R q g) (u : World) (x : WhirOodBinding.Node 15) :=
  Chain step start q aux u x ∨ x.ok

theorem sound (betaPlan : Fin r → Request) (etaPlan : Fin s → Request)
    (data : Parent → Input → View r → Data) (restore : Parent → Input → View s → Data × K)
    (mask : Input → Cache → View s → Mask) (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q ∧
      ∀ u ∉ exc, WhirAuthenticatedChain.All step start q slots u ∧ Bound pr ctx step start q u ∧
        ∀ a, Observed pr a u step start q →
        ∀ pb qb b pe qe z, let log := (history step q start u).2
        (child pr a u).input <+: pb → (child pr a u).input <+: pe →
        WhirGamma.completed pr betaTag pb qb b (shared u) log →
        WhirGamma.completed pr etaTag pe qe z (shared u) log →
        ∀ vb ve, Ready pr pb betaPlan u vb → Ready pr pe etaPlan u ve →
          restore a pe ve = (data a pb vb,b) →
          let old := oldAt step start q pr etaTag pe u
          let p := packet (commits ctx a) old (data a pb vb) b (mask pe old ve)
          All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
          ∀ state : WhirSharedSumcheck.State K, state.size = 2^15 →
            state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims z →
            Certified step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx z),state⟩ →
            ∃ e : Extraction (p.frame aux.first.toConfig),
              (cross e p.weights p.sent).actual = p.sent := by
  let make := fun pe old ve =>
    let a := select pr pe old
    packet (commits ctx a) old (restore a pe ve).1 (restore a pe ve).2 (mask pe old ve)
  let tab := fun pb old vb =>
    let a := select pr pb old
    table aux.first.toConfig (commits ctx a) old (data a pb vb)
  obtain ⟨e,se,he⟩ := WhirAuthenticatedChain.auxiliary step start q slots aux le_rfl hq
  obtain ⟨f,sf,hf⟩ := WhirEtaTransfer.charged step start q pr etaPlan
    (fun pre old v => (make pre old v).frame aux.first.toConfig)
  obtain ⟨c,sc,hc⟩ := WhirBetaCandidates.charged step start q pr betaPlan tab
  obtain ⟨d,sd,hd⟩ := WhirForkCache.sound pr ctx step start q
  refine ⟨(e ∪ f) ∪ (c ∪ d),(measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add se sf))
    ((measure_union_le _ _).trans (add_le_add sc (sd.trans (WhirForkCache.numeric q hq))))),?_⟩
  intro u out
  obtain ⟨auth,ok⟩ := he u (fun h => out (.inl (.inl h)))
  have bound := hd u (fun h => out (.inr (.inr h)))
  refine ⟨auth,bound,?_⟩
  intro a obs pb qb b pe qe z log bp ep db de vb ve rb re restored old p
  obtain ⟨eb,earlier⟩ := bound a obs pb betaTag qb b bp db
  obtain ⟨ee,held⟩ := bound a obs pe etaTag qe z ep de
  refine ⟨held,?_⟩
  intro state len wt sig path
  have eta := hf u (fun h => out (.inl (.inr h))) pe qe z de ve re
  have beta := hc u (fun h => out (.inr (.inl h))) pb qb b db vb rb
  unfold oldAt at eb ee
  dsimp only [WhirEtaTransfer.snapshot,make] at eta
  rw [ee,restored] at eta
  have valid := path.elim (ok _) id
  have solved := WhirEtaTransfer.transfer eta
    (WhirEtaTransfer.grouped_link aux.first.toConfig p.ctx p.base p.mask p.weight p.claims z
      threshold state len wt sig) valid
  obtain ⟨ext,opened⟩ := p.opened aux.first.toConfig solved
  have agree := same aux.first.toConfig earlier held (data a pb vb) b (mask pe old ve)
  dsimp only [WhirBetaCandidates.snapshot,tab] at beta
  rw [eb] at beta
  exact ⟨ext,beta _ agree ext opened⟩

end
end FormalProof4FHE.HasteBoots.WhirForkBridge
