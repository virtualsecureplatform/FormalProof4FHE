module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge
public import FormalProof4FHE.HasteBoots.WhirPooledAdaptive
public import FormalProof4FHE.HasteBoots.WhirHonestWindowBridge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledBridge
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
open WhirHonestAdaptiveBridge
open WhirPooledVolume (volume)
noncomputable section

variable {X S R : Type} (prep : OracleProgram.Program X) (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r s g : ℕ} (pr ctx : Digest)

def price (q : ℕ) (v : ENNReal) :=
  v * (1 / 2^184) + (q * (1 / 2^215) + WhirForkCache.budget q)

def ledger (q cap n : ℕ) (v : ENNReal) := price q v +
  (WhirHonestWindowBridge.linear q cap n + cost q 5)
def budget (q cap n : ℕ) (v : ENNReal) := ledger q cap n v + (cost q 1 + cost q 3)

theorem sound (betaPlan : X → Fin r → Request) (etaPlan : X → Fin s → Request)
    (data : X → Parent → Input → View r → Data) (restore : X → Parent → Input → View s → Data × K)
    (mask : Input → Cache → View s → Mask) (cfg : X → Config 15 2 13 106 g)
    (threshold : ∀ x, WhirEtaCounting.initial.A ≤ (cfg x).cert.A)
    (guarded : Fresh prep pr) :
    ∃ exc : Set World, law exc ≤ price q (volume step start q) ∧ ∀ u ∉ exc, (path prep u).length ≤ q →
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
  obtain ⟨f,sf,hf⟩ := WhirPooledAdaptive.charge prep q step start pr etaTag (fun _ => s) etaPlan
    (fun x pe old ve => WhirEtaTransfer.bad ((make x pe old ve).frame (cfg x))) (2^71)
    (fun _ _ _ _ => WhirHonestWorkEta.good_count _)
  obtain ⟨c,sc,hc⟩ := WhirHonestAdaptiveScalar.charge prep q step start pr betaTag (fun _ => r) betaPlan
    (fun x pb old vb => WhirBetaCandidates.bad (tab x pb old vb)) (4 * 2^36 * 3)
    (fun _ _ _ _ => WhirBetaCandidates.bound _)
  obtain ⟨d,sd,hd⟩ := WhirForkCache.sound pr ctx step start q
  refine ⟨f ∪ (c ∪ d),(measure_union_le _ _).trans (add_le_add
    (sf.trans (mul_le_mul_of_nonneg_left (by
      simpa [WhirPriorScalars.rate] using WhirHonestWorkEta.numeric 1) bot_le))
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
end FormalProof4FHE.HasteBoots.WhirPooledBridge
