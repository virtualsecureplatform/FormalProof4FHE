module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkEta
public import FormalProof4FHE.HasteBoots.WhirHonestScalarScope
public import FormalProof4FHE.HasteBoots.WhirForkGates
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
public import FormalProof4FHE.HasteBoots.WhirHonestNonceState
import all Init.Data.String.Defs

@[expose] public section
/-! Charge gate and batch errors against the selected predicate at first
exposure. Direct WHIR evidence already supplies the initial row predicate. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge
open WhirHonestScalarScope (Fresh laterFresh)
open WhirHonestScalarFrame (later)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirAuxFork (Parent child Observed)
open WhirForkCache (Bound commits select)
open WhirCacheAgreement (All oldAt)
open WhirGoldFour (K)
open WhirPriorScalars (Ready View Request)
open WhirSharedMachine (history shared)
open WhirMultiProof (Cache mixed)
open WhirBatchBridge (packet table Data Mask same)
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

variable {X S R : Type} (prep : OracleProgram.Program X) (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r s g : ℕ} (pr ctx : Digest)

private theorem fresh (guarded : Fresh prep pr) (a : Parent) (u : World) {pre tag : Input}
    (pref : (child pr a u).input <+: pre) (label : later tag) :
    WhirRowSearch.streamKey pr tag pre ∉ WhirMerkleCache.keys (path prep u) := by
  apply laterFresh guarded u tag pre _ label
  obtain ⟨rest,rfl⟩ := pref
  obtain ⟨_,eq⟩ := WhirAuxFork.child_header pr a u
  rw [eq]
  rfl

theorem charge (cfg : X → Config 15 2 13 106 g) (tag : Input) (plan : X → Fin r → Request)
    (test : X → Parent → Input → View r → Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ x a p v b c, (univ.filter (test x a p v b c)).card ≤ k)
    (guarded : Fresh prep pr) (label : later tag) :
    ∃ exc : Set World, law exc ≤ cost q k ∧ ∀ u ∉ exc, (path prep u).length ≤ q →
      let x := answer prep u
      Bound pr ctx step start q u →
      ∀ a, Observed pr a u step start q → ∀ pre post z, (child pr a u).input <+: pre →
      WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
      ∀ v, Ready pr pre (plan x) u v →
      ∀ old, All (commits ctx a) old (WhirMerkleCache.cache step start q u) →
      ∀ (d : Data) b (m : Mask) (e : Extraction ((packet (commits ctx a) old d b m).frame (cfg x))),
        ¬ test x a pre v (e.base 0) (e.base 3) z := by
  let tab := fun x a old => table (cfg x) (commits ctx a) old ⟨0,0⟩
  obtain ⟨e,sz,h⟩ := WhirHonestAdaptiveScalar.charge prep q step start pr tag (fun _ => r) plan
    (fun x pre old v => let a := select pr pre old
                        anyPair 3 (tab x a old) (test x a pre v)) (2^33*k)
    (fun x pre _ v => pair_count 3 _ _ _ (small x _ pre v))
  refine ⟨e,sz.trans (le_add_right le_rfl),?_⟩
  intro u out le x bound a obs pre post z pref done v ready old held d b m ext
  obtain ⟨eq,top⟩ := bound a obs pre tag post z pref done
  have clean := h u out le pre post z (fresh prep pr guarded a u pref label) done v ready
  change ¬ anyPair 3 (tab x (select pr pre (oldAt step start q pr tag pre u)) _)
    (test x (select pr pre (oldAt step start q pr tag pre u)) pre v) z at clean
  rw [eq] at clean
  have good := same (cfg x) top held d b m
  exact exclude ⟨good.domain,good.words⟩ ext clean

/-- Direct opening evidence already accounts for the WHIR rounds. Only
the two batching challenges and the fork cache remain here. -/
def directCost (q : ℕ) :=
  (q : ENNReal) * (1 / 2^184) +
    (q * (1 / 2^215) + WhirForkCache.budget q)

theorem directCost_le (q : ℕ) (hq : q ≤ 2^128) : directCost q ≤ WhirBatchBridge.budget q :=
  add_le_add ((mul_le_mul_of_nonneg_left (by gcongr <;> norm_num : (1 / 2^184 : ENNReal) ≤ 1 / 2^170)
    (bot_le : (0 : ENNReal) ≤ q)).trans le_add_self)
    (add_le_add le_rfl (WhirForkCache.numeric q hq))

theorem sound (betaPlan : X → Fin r → Request) (etaPlan : X → Fin s → Request)
    (data : X → Parent → Input → View r → Data) (restore : X → Parent → Input → View s → Data × K)
    (mask : Input → Cache → View s → Mask) (cfg : X → Config 15 2 13 106 g)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A)
    (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ directCost q ∧ ∀ u ∉ exc, (path prep u).length ≤ q →
      let x := answer prep u
      Bound pr ctx step start q u ∧
        ∀ a, Observed pr a u step start q →
        ∀ pb qb b pe qe z, let log := (history step q start u).2
        (child pr a u).input <+: pb → (child pr a u).input <+: pe →
        WhirGamma.completed pr betaTag pb qb b (shared u) log →
        WhirGamma.completed pr etaTag pe qe z (shared u) log →
        ∀ vb ve, Ready pr pb (betaPlan x) u vb → Ready pr pe (etaPlan x) u ve →
          restore x a pe ve = (data x a pb vb,b) →
          let old := oldAt step start q pr etaTag pe u
          let p := packet (commits ctx a) old (data x a pb vb) b (mask pe old ve)
          All (commits ctx a) old (WhirMerkleCache.cache step start q u) ∧
          ∀ state : WhirSharedSumcheck.State K, state.size = 2^15 →
            state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims z →
            WhirOodBinding.Holds ((cfg x).src (mixed p.base p.mask p.ctx z)) state →
            ∃ e : Extraction (p.frame (cfg x)),
              (cross e p.weights p.sent).actual = p.sent := by
  let make := fun x pe old ve =>
    let a := select pr pe old
    packet (commits ctx a) old (restore x a pe ve).1 (restore x a pe ve).2 (mask pe old ve)
  let tab := fun x pb old vb =>
    let a := select pr pb old
    table (cfg x) (commits ctx a) old (data x a pb vb)
  obtain ⟨f,sf,hf⟩ := WhirHonestAdaptiveScalar.charge prep q step start pr etaTag (fun _ => s) etaPlan
    (fun x pe old ve => WhirEtaTransfer.bad ((make x pe old ve).frame (cfg x))) (2^71)
    (fun _ _ _ _ => WhirHonestWorkEta.good_count _)
  obtain ⟨c,sc,hc⟩ := WhirHonestAdaptiveScalar.charge prep q step start pr betaTag (fun _ => r) betaPlan
    (fun x pb old vb => WhirBetaCandidates.bad (tab x pb old vb)) (4 * 2^36 * 3)
    (fun _ _ _ _ => WhirBetaCandidates.bound _)
  obtain ⟨d,sd,hd⟩ := WhirForkCache.sound pr ctx step start q
  refine ⟨f ∪ (c ∪ d),(measure_union_le _ _).trans (add_le_add
    (sf.trans (WhirHonestWorkEta.numeric q))
    ((measure_union_le _ _).trans (add_le_add (sc.trans (WhirBetaCandidates.numeric q))
      sd))),?_⟩
  intro u out le x
  have bound := hd u (fun h => out (.inr (.inr h)))
  refine ⟨bound,?_⟩
  intro a obs pb qb b pe qe z log bp ep db de vb ve rb re restored old p
  obtain ⟨eb,earlier⟩ := bound a obs pb betaTag qb b bp db
  obtain ⟨ee,held⟩ := bound a obs pe etaTag qe z ep de
  refine ⟨held,?_⟩
  intro state len wt sig valid
  have eta : WhirEtaTransfer.Good ((make x pe old ve).frame (cfg x)) z :=
    not_not.mp (hf u (fun h => out (.inl h)) le pe qe z
      (fresh prep pr guarded a u ep (by unfold later WhirHonestScalarFrame.other; decide +kernel)) de ve re)
  have beta : ¬ WhirBetaCandidates.bad (tab x pb (oldAt step start q pr betaTag pb u) vb) b :=
    hc u (fun h => out (.inr (.inl h))) le pb qb b
      (fresh prep pr guarded a u bp (by unfold later WhirHonestScalarFrame.other; decide +kernel)) db vb rb
  dsimp only [make] at eta
  rw [ee,restored] at eta
  have solved := WhirEtaTransfer.transfer eta
    (WhirEtaTransfer.grouped_link (cfg x) p.ctx p.base p.mask p.weight p.claims z
      (threshold x) state len wt sig) valid
  obtain ⟨ext,opened⟩ := p.opened (cfg x) solved
  have agree := same (cfg x) earlier held (data x a pb vb) b (mask pe old ve)
  dsimp only [tab] at beta
  rw [eb] at beta
  exact ⟨ext,WhirBetaCandidates.verified agree ext beta opened⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge
