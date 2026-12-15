module
public import FormalProof4FHE.HasteBoots.WhirGateSteps

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateTransfer
open WhirGoldFour (K)
open WhirGateSteps WhirGateCubic WhirGateLayout WhirGateMask
open WhirLedgerCandidates (charge cost)
open WhirPriorScalars (View Ready Request rate)
open WhirSharedMachine (shared history)
open WhirSharedSumcheck (State etaTag)
open WhirCacheAgreement (Commitments oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open WhirStageReplay (Schedule Trace values ve earlyView midView)
open WhirOtp (Memory)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

def rTag := utf8 "AuxZkBatch gate zerocheck r"
def zTag := utf8 "AuxZkBatch gate sc z"

variable {k n m r l g : ℕ}

structure Draw (n m k : ℕ) where
  circuit : Circuit n m k
  index : Fin k
  rs : Vec k
  zs : Vec k
  rho : K
  msg : Msg

structure Reader (n m k l : ℕ) where
  plan : Fin l → Request
  roots : Input → Commitments
  read : Input → View l → Draw n m k

def testR (d : Draw n m k) (a b : Memory) :=
  badR (aggregate d.circuit a b) d.rs d.index

def testZ (d : Draw n m k) (a b : Memory) :=
  badZ (masked d.circuit a b d.rs d.rho) d.zs d.index d.msg

def Matches (i : Fin k) (u v : Vec k) := ∀ j, j < i → u j = v j

theorem agree {i : Fin k} {u v : Vec k} (h : Matches i u v) (b : Cube k) (x : K) :
    cut u i b x = cut v i b x := by
  funext j
  by_cases lt : j < i <;> simp [cut,lt,h j]

theorem beforeR {i : Fin k} {u v : Vec k} (h : Matches i u v) (f : Vec k → K) :
    badR f u i = badR f v i := by
  funext x
  simp only [badR,agree h]

theorem beforeZ {i : Fin k} {u v : Vec k} (h : Matches i u v) (f : Vec k → K) (p : Msg) :
    badZ f u i p = badZ f v i p := by
  funext x
  simp only [badZ,line,agree h]

variable (profile : Digest) (rd : Reader n m k l)

def Receipts (u : World) (log : List Observation) (roots : Commitments)
    (c : Circuit n m k) (t : Round k) (p : Fin k → Msg) :=
  (∀ i, ∃ pre post v,
    WhirGamma.completed profile rTag pre post (t.r i) (shared u) log ∧
    Ready profile pre rd.plan u v ∧ rd.roots pre = roots ∧
    (rd.read pre v).circuit = c ∧ (rd.read pre v).index = i ∧ Matches i (rd.read pre v).rs t.r) ∧
  (∀ i, ∃ pre post v,
    WhirGamma.completed profile zTag pre post (t.z i) (shared u) log ∧
    Ready profile pre rd.plan u v ∧ rd.roots pre = roots ∧
    (rd.read pre v).circuit = c ∧ (rd.read pre v).index = i ∧ (rd.read pre v).rs = t.r ∧
    (rd.read pre v).rho = t.rho ∧ (rd.read pre v).msg = p i ∧ Matches i (rd.read pre v).zs t.z)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (s : Schedule r n) (mask : Input → Cache → View (r+3) → Mask)

def budget (q n : ℕ) := WhirLedgerTransfer.budget q n + (cost q 1 + cost q 3)

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ (tr : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := tr.c ++ tr.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (s.roots tr.p) old (values profile s tr v) tr.beta (mask pe old (ve profile s tr v))
        ∀ (c : Circuit n m k) (t : Round k) (msgs : Fin k → Msg) (claims : ℕ → K),
        Ready profile pe s.plan u v →
        s.book tr.p (earlyView profile s v) = book c →
        s.last (tr.a ++ tr.gap) tr.z (midView profile s v) = terminal c t →
        t.rho ≠ 0 → Recurrence t msgs claims →
        Receipts profile rd u (history step q start u).2 (s.roots tr.p) c t msgs →
        WhirCacheAgreement.All (s.roots tr.p) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims tr.eta →
          Chain step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx tr.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            ((terminal c t).bind (ext.base 0) (ext.base 3)).Consistent ∧
            (∀ i, (c.equations i).value (ext.base 0) (ext.base 3) = 0) ∧
            Correct c (ext.base 0) (ext.base 3) := by
  obtain ⟨e,se,he⟩ := WhirLedgerTransfer.sound profile s step start q mask aux slots hq threshold
  obtain ⟨a,sa,ha⟩ := charge step start q profile aux.first.toConfig rTag rd.plan rd.roots
    (fun pre v => testR (rd.read pre v)) 1 (fun pre v x y => countR _ _ _ x y)
  obtain ⟨b,sb,hb⟩ := charge step start q profile aux.first.toConfig zTag rd.plan rd.roots
    (fun pre v => testZ (rd.read pre v)) 3 (fun pre v x y => countZ _ _ _ x y _ _ _)
  refine ⟨e ∪ (a ∪ b),(measure_union_le _ _).trans (add_le_add se
    ((measure_union_le _ _).trans (add_le_add sa sb))),?_⟩
  intro u out
  obtain ⟨auth,ledger⟩ := he u (fun h => out (.inl h))
  refine ⟨auth,?_⟩
  intro tr v pe old p c t msgs claims ready bookEq endEq nz run rc
  have transfer := ledger tr v ready
  rw [bookEq,endEq] at transfer
  obtain ⟨held,accepted⟩ := transfer (valid c t) nz
  refine ⟨held,?_⟩
  intro state sz wt sigma path
  obtain ⟨ext,eq,ok,zero⟩ := accepted state sz wt sigma path
  refine ⟨ext,eq,ok,zero,WhirGateSteps.sound c _ _ t msgs claims run ok ?_ ?_⟩
  · intro i
    obtain ⟨pre,post,w,done,read,root,hc,hi,hr,hp,hm,hz⟩ := rc.2 i
    have safe := hb u (fun h => out (.inr (.inr h))) _ _ _ done w read
    rw [root] at safe
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testZ,hc,hi,hr,hp,hm,beforeZ hz] at no
    exact no
  · intro i
    obtain ⟨pre,post,w,done,read,root,hc,hi,hr⟩ := rc.1 i
    have safe := ha u (fun h => out (.inr (.inl h))) _ _ _ done w read
    rw [root] at safe
    have no := safe old held (values profile s tr v) tr.beta (mask pe old (ve profile s tr v)) ext
    rw [testR,hc,hi,beforeR hr] at no
    exact no

theorem numeric (hq : q ≤ 2^128) :
    budget q n ≤ WhirLedgerTransfer.budget q n +
      ((q : ENNReal) * (1 / 2^222) + q * (1 / 2^254) +
      (q * (1 / 2^221) + q * (1 / 2^254))) := by
  have nz : 0 < WhirParameters.goldExt4Size := by decide +kernel
  have small (a b : ℕ) (le : (2^33*a)*2^b ≤ WhirParameters.goldExt4Size) :
      rate q (2^33*a) ≤ (q : ENNReal) * (1 / 2^b) := by
    unfold rate
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [ENNReal.div_le_iff (by positivity) (by finiteness),mul_comm (1 / 2^b : ENNReal),
      ← mul_div_assoc,mul_one]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness))]
    exact_mod_cast le
  have h := WhirCacheAgreement.numeric q hq
  exact add_le_add le_rfl (add_le_add (add_le_add (small 1 222 (by decide +kernel)) h)
    (add_le_add (small 3 221 (by decide +kernel)) h))

end
end FormalProof4FHE.HasteBoots.WhirGateTransfer
