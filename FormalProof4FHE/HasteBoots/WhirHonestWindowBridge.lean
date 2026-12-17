module
public import FormalProof4FHE.HasteBoots.WhirHonestTightPairs
public import FormalProof4FHE.HasteBoots.WhirHonestWindowScalar
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveBridge

@[expose] public section
/-! Only the scalar candidate term needs the shorter command count. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowBridge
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
open WhirBatchBridge (packet table Data Mask same budget)
open WhirEtaBase (Extraction cross)
open WhirOodBinding (Config Auxiliary Chain)
open WhirAuxBatch (betaTag)
open WhirSharedSumcheck (etaTag)
open WhirLedgerCandidates (anyPair exclude cost)
open WhirOtp (Memory)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

variable {X S R : Type} (prep : OracleProgram.Program X) (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r s g : ℕ} (pr ctx : Digest)

open WhirHonestWindowScalar (Fits)
open WhirHonestAdaptiveBridge (fresh)

def linear (q b n : ℕ) := WhirPriorScalars.rate b (WhirHonestTightPairs.limit * n) + 4 * WhirCacheAgreement.risk q
def ledger (q b n : ℕ) := WhirBatchBridge.budget q + (linear q b n + cost q 5)
def budget (q b n : ℕ) := ledger q b n + (cost q 1 + cost q 3)

def directLedger (q b n : ℕ) := WhirHonestAdaptiveBridge.directCost q + (linear q b n + cost q 5)
def directBudget (q b n : ℕ) := directLedger q b n + (cost q 1 + cost q 3)

theorem directLedger_le (q b n : ℕ) (hq : q ≤ 2^128) : directLedger q b n ≤ ledger q b n :=
  add_le_add (WhirHonestAdaptiveBridge.directCost_le q hq) le_rfl

theorem directBudget_le (q b n : ℕ) (hq : q ≤ 2^128) : directBudget q b n ≤ budget q b n :=
  add_le_add (directLedger_le q b n hq) le_rfl

theorem leLedger (q n : ℕ) : ledger q q n ≤ WhirLedgerTransfer.budget q n := by
  unfold ledger linear WhirLedgerTransfer.budget cost WhirPriorScalars.rate
  have h : WhirHonestTightPairs.limit ≤ 2^33 := by decide
  gcongr

theorem leBudget (q n : ℕ) : budget q q n ≤ WhirGateTransfer.budget q n :=
  add_le_add (leLedger q n) le_rfl

theorem charge (cap : ℕ) (cfg : X → Config 15 2 13 106 g) (tag : Input) (plan : X → Fin r → Request)
    (test : X → Parent → Input → View r → Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ x a p v b c, (univ.filter (test x a p v b c)).card ≤ k)
    (guarded : Fresh prep pr) (label : later tag) :
    ∃ exc : Set World, law exc ≤ linear q cap k ∧ ∀ u ∉ exc,
      Fits prep q cap step start u → (path prep u).length ≤ q →
      let x := answer prep u
      Bound pr ctx step start q u →
      ∀ a, Observed pr a u step start q → ∀ pre post z, (child pr a u).input <+: pre →
      WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
      ∀ v, Ready pr pre (plan x) u v →
      ∀ old, All (commits ctx a) old (WhirMerkleCache.cache step start q u) →
      ∀ (d : Data) b (m : Mask) (e : Extraction ((packet (commits ctx a) old d b m).frame (cfg x))),
        ¬ test x a pre v (e.base 0) (e.base 3) z := by
  let tab := fun x a old => table (cfg x) (commits ctx a) old ⟨0,0⟩
  obtain ⟨e,sz,h⟩ := WhirHonestWindowScalar.charge prep q cap step start pr tag (fun _ => r) plan
    (fun x pre old v => let a := select pr pre old
                        anyPair 3 (tab x a old) (test x a pre v)) (WhirHonestTightPairs.limit * k)
    (fun x pre _ v => WhirHonestTightPairs.pair_count 3 _ _ _ (small x _ pre v))
  refine ⟨e,sz.trans (le_add_right le_rfl),?_⟩
  intro u out fit le x bound a obs pre post z pref done v ready old held d b m ext
  obtain ⟨eq,top⟩ := bound a obs pre tag post z pref done
  have clean := h u out fit le pre post z (fresh prep pr guarded a u pref label) done v ready
  change ¬ anyPair 3 (tab x (select pr pre (oldAt step start q pr tag pre u)) _)
    (test x (select pr pre (oldAt step start q pr tag pre u)) pre v) z at clean
  rw [eq] at clean
  have good := same (cfg x) top held d b m
  exact exclude ⟨good.domain,good.words⟩ ext clean

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowBridge
