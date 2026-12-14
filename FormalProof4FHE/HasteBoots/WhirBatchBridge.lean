module
public import FormalProof4FHE.HasteBoots.WhirCacheAgreement
public import FormalProof4FHE.HasteBoots.WhirBetaCandidates

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirBatchBridge
open WhirCacheAgreement WhirMultiProof WhirEtaBase WhirOodBinding
open WhirBetaCandidates (Same Table)
open WhirGoldFour (K)
open WhirPriorScalars (View Ready Request)
open WhirSharedSumcheck (etaTag)
open WhirAuxBatch (betaTag)
open WhirSharedMachine (history shared)
open WhirFoldTransfer (layout)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open InputIndexedOracle NativeTranscript MeasureTheory
open scoped Classical
noncomputable section

/-- The projection uses only the cache and descriptor. No response
blocks or auxiliary hashes enter the definition of a committed word. -/
def project (old : Cache) (d : Descriptor) : BaseProof 2 :=
  if h : d.slot.val < d.count.val then
    ⟨d.count.val,⟨d.slot.val,h⟩,⟨old,d.tree,0,[]⟩⟩
  else ⟨1,0,⟨old,d.tree,0,[]⟩⟩

def base (c : Commitments) (old : Cache) (u : Fin 4) :=
  project old (metadata c.ctx old (c.roots u))

def cell (ctx : Digest) (b : BaseProof 2) (i : Fin (2^15)) (j : Fin (2^2)) :=
  algebraMap Goldilocks K (baseValue (b.proof.data ctx 15 i.val b.slot j))

theorem project_same (ctx : Digest) {old final : Cache} (le : Extends old final)
    (d : Descriptor) (safe : Safe old final d.tree 15)
    (i : Fin (2^15)) (j : Fin (2^2)) :
    cell ctx (project old d) i j = cell ctx (project final d) i j := by
  unfold project
  split <;> simp only [cell,GroupProof.data,word_same _ _ le safe _ i.isLt]

theorem base_same {c : Commitments} {old final : Cache} (h : All c old final)
    (u : Fin 4) (i : Fin (2^15)) (j : Fin (2^2)) :
    cell c.ctx (base c old u) i j = cell c.ctx (base c final u) i j := by
  obtain ⟨eq,safe⟩ := descriptor h.1 (h.2 u)
  unfold base
  rw [← eq]
  exact project_same _ h.1 _ safe i j

structure Data where
  weights : Fin 4 → ℕ → K
  sent : Fin 4 → Fin 4 → K

structure Mask where
  proof : GroupProof 4 2
  claim : K

def packet (c : Commitments) (old : Cache) (a : Data) (b : K) (m : Mask) : Packet :=
  ⟨c.ctx,base c old,m.proof,a.weights,a.sent,b,m.claim⟩

variable {g : ℕ} (cfg : Config 15 2 13 106 g)

def table (c : Commitments) (old : Cache) (a : Data) : Table where
  xs := WhirCosetEvaluation.domain cfg.w 17
  distinct := by
    simpa using WhirCosetEvaluation.injective (b := 17) (k := 0)
      (w := cfg.w) WhirGoldFour.two (by decide) (by decide) cfg.half
  words := fun u i => cell c.ctx (base c old u) ((layout 15 2).symm i).1 ((layout 15 2).symm i).2
  weights := a.weights
  sent := a.sent

theorem same {c : Commitments} {early later final : Cache}
    (h : All c early final) (k : All c later final) (a : Data) (b : K) (m : Mask) :
    Same (table cfg c early a) ((packet c later a b m).frame cfg) := by
  refine ⟨rfl,?_⟩
  intro u
  funext i
  simp only [table,Packet.frame,WhirEtaTransfer.grouped,packet,rows,Fin.snoc_castSucc]
  exact (base_same h u _ _).trans (base_same k u _ _).symm

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    {r s : ℕ} (profile : Digest) (betaPlan : Fin r → Request) (etaPlan : Fin s → Request)
    (beforeBeta beforeEta : Input → Commitments) (data : Input → View r → Data)
    (restore : Input → View s → Data × K) (mask : Input → Cache → View s → Mask)

def budget (q : ℕ) :=
  (((q : ENNReal) * (1 / 2^168 + 1 / 2^381) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128))
      + (q : ENNReal) * (1 / 2^170)) +
    ((q : ENNReal) * (1 / 2^215) + (q * (1 / 2^254) + q * (1 / 2^254)))

/-- The same exception set works for all beta and eta receipts. There
is no condition on the order of their first oracle observations. -/
theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q ∧
      ∀ u ∉ exc, WhirAuthenticatedChain.All step start q slots u ∧
        ∀ pb qb b pe qe z, let log := (history step q start u).2
        WhirGamma.completed profile betaTag pb qb b (shared u) log →
        WhirGamma.completed profile etaTag pe qe z (shared u) log →
        ∀ vb ve, Ready profile pb betaPlan u vb → Ready profile pe etaPlan u ve →
          beforeBeta pb = beforeEta pe → restore pe ve = (data pb vb,b) →
          let old := oldAt step start q profile etaTag pe u
          let p := packet (beforeEta pe) old (data pb vb) b (mask pe old ve)
          All (beforeEta pe) old (WhirMerkleCache.cache step start q u) ∧
          ∀ state : WhirSharedSumcheck.State K, state.size = 2^15 →
            state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims z →
            Chain step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx z),state⟩ →
            ∃ e : Extraction (p.frame aux.first.toConfig),
              (cross e p.weights p.sent).actual = p.sent := by
  let make := fun pe old ve =>
    packet (beforeEta pe) old (restore pe ve).1 (restore pe ve).2 (mask pe old ve)
  let tab := fun pb old vb => table aux.first.toConfig (beforeBeta pb) old (data pb vb)
  obtain ⟨a,sa,ha⟩ := authenticated step start q profile etaPlan make aux slots hq threshold
  obtain ⟨c,sc,hc⟩ := WhirBetaCandidates.charged step start q profile betaPlan tab
  obtain ⟨d,sd,hd⟩ := four step start q profile betaTag beforeBeta
  obtain ⟨f,sf,hf⟩ := four step start q profile etaTag beforeEta
  have size := WhirCacheAgreement.numeric q hq
  refine ⟨a ∪ (c ∪ (d ∪ f)),(measure_union_le _ _).trans (add_le_add sa
    ((measure_union_le _ _).trans (add_le_add sc ((measure_union_le _ _).trans
      (add_le_add (sd.trans size) (sf.trans size)))))),?_⟩
  intro u out
  obtain ⟨auth,ok⟩ := ha u (fun h => out (.inl h))
  refine ⟨auth,?_⟩
  intro pb qb b pe qe z log db de vb ve rb re roots restored old p
  have held := hf u (fun h => out (.inr (.inr (.inr h)))) pe qe z de
  refine ⟨held,?_⟩
  intro state len wt sig path
  have eta := ok pe qe z de ve re
  dsimp only [make] at eta
  rw [restored] at eta
  obtain ⟨e,opened⟩ := eta state len wt sig path
  have earlier := hd u (fun h => out (.inr (.inr (.inl h)))) pb qb b db
  have later := held
  rw [roots] at earlier
  have agree := same aux.first.toConfig earlier later (data pb vb) b (mask pe old ve)
  have beta := hc u (fun h => out (.inr (.inl h))) pb qb b db vb rb
  unfold WhirBetaCandidates.snapshot tab at beta
  rw [roots] at beta
  exact ⟨e,beta _ agree e opened⟩

end
end FormalProof4FHE.HasteBoots.WhirBatchBridge
