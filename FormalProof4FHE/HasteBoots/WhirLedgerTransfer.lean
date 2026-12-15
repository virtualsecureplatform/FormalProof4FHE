module
public import FormalProof4FHE.HasteBoots.WhirStageReplay
public import FormalProof4FHE.HasteBoots.WhirLedgerCandidates

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLedgerTransfer
open WhirGoldFour (K)
open WhirStageWeights WhirStageReplay WhirLedgerCandidates
open WhirPriorScalars (View Ready back rate)
open WhirSharedMachine (history shared)
open WhirSharedSumcheck (etaTag State)
open WhirAuxBatch (linTag foldTag)
open WhirCacheAgreement (oldAt)
open WhirOodBinding (Auxiliary Chain)
open WhirBatchBridge (Mask packet)
open WhirEtaBase (Extraction cross)
open WhirMultiProof (Cache mixed)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open scoped Classical
noncomputable section

variable {r n g : ℕ} (profile : Digest) (s : Schedule r n)

def early (p : Input) (v : View r) := lin (s.book p v)
def later (p : Input) (v : View (r+1)) :=
  fold (s.book (p.take s.L) (back profile s.plan s.L (Fin.tail v)))
    (s.last p (v 0) (Fin.tail v)) (v 0)

theorem early_count (p : Input) (v : View r) (a c : WhirOtp.Memory) :
    (univ.filter (early s p v a c)).card ≤ n :=
  WhirAuxLinear.count (((s.book p v).bind a c).coefficients)

theorem later_count (p : Input) (v : View (r+1)) (a c : WhirOtp.Memory) :
    (univ.filter (later profile s p v a c)).card ≤ 5 :=
  WhirAuxLinear.fold_count
    ((s.book (p.take s.L) (back profile s.plan s.L (Fin.tail v))).bind a c)
    ((s.last p (v 0) (Fin.tail v)).bind a c) (v 0)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (mask : Input → Cache → View (r+3) → Mask)

def budget (q n : ℕ) := WhirBatchBridge.budget q + (cost q n + cost q 5)

theorem numeric (hq : q ≤ 2^128) (limit : n ≤ 2048) :
    budget q n ≤ WhirBatchBridge.budget q +
      ((q : ENNReal) * (1 / 2^211) + q * (1 / 2^254) +
      (q * (1 / 2^219) + q * (1 / 2^254))) := by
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
  exact add_le_add le_rfl (add_le_add (add_le_add (small n 211
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ limit)).trans (by decide +kernel))) h)
    (add_le_add (small 5 219 (by decide +kernel)) h))

theorem sound (aux : Auxiliary S R q g)
    (slots : Fin 8 → WhirAuthenticatedChain.Slot S R) (hq : q ≤ 2^128)
    (threshold : WhirEtaCounting.initial.A ≤ aux.first.cert.A) :
    ∃ exc : Set World, law exc ≤ budget q n ∧ ∀ u ∉ exc,
      WhirAuthenticatedChain.All step start q slots u ∧
      ∀ (t : Trace profile u (history step q start u).2 s.L s.B s.C) (v : View r),
        let pe := t.c ++ t.gap''
        let old := oldAt step start q profile etaTag pe u
        let p := packet (s.roots t.p) old (values profile s t v) t.beta (mask pe old (ve profile s t v))
        let b := s.book t.p (earlyView profile s v)
        let e := s.last (t.a ++ t.gap) t.z (midView profile s v)
        Ready profile pe s.plan u v → Valid b e → e.rho ≠ 0 →
        WhirCacheAgreement.All (s.roots t.p) old (WhirMerkleCache.cache step start q u) ∧
        ∀ state : State K, state.size = 2^15 →
          state.weight = p.weight → state.sigma = WhirAuxLinear.combine p.claims t.eta →
          Chain step start q aux u ⟨aux.first.src (mixed p.base p.mask p.ctx t.eta),state⟩ →
          ∃ ext : Extraction (p.frame aux.first.toConfig),
            (cross ext p.weights p.sent).actual = p.sent ∧
            (e.bind (ext.base 0) (ext.base 3)).Consistent ∧
            ∀ i, (b.equations i).value (ext.base 0) (ext.base 3) = 0 := by
  obtain ⟨a,sa,ha⟩ := WhirBatchBridge.sound step start q profile (second s) (third s)
    (commits s) (commits s) (WhirStageReplay.data profile s) (restore profile s) mask aux slots hq threshold
  obtain ⟨l,sl,hl⟩ := charge step start q profile aux.first.toConfig linTag s.plan s.roots
    (early s) n (early_count s)
  obtain ⟨f,sf,hf⟩ := charge step start q profile aux.first.toConfig foldTag (first s)
    (commits s) (later profile s) 5 (later_count profile s)
  refine ⟨a ∪ (l ∪ f),(measure_union_le _ _).trans (add_le_add sa
    ((measure_union_le _ _).trans (add_le_add sl sf))),?_⟩
  intro u out
  obtain ⟨auth,bridge⟩ := ha u (fun h => out (.inl h))
  refine ⟨auth,?_⟩
  intro t v pe old p b e ready valid nz
  have h := replay profile s t v ready
  have roots : commits s (t.b ++ t.gap') = commits s (t.c ++ t.gap'') := by
    rw [commits,commits,h.prior,h.full]
  have opened := bridge _ _ _ _ _ _ t.stage t.batch _ _ h.beta h.eta roots (by rw [h.fromBeta,h.fromEta])
  dsimp only [commits] at opened
  rw [h.full,h.fromBeta] at opened
  obtain ⟨held,accept⟩ := opened
  refine ⟨held,?_⟩
  intro state sz wt sigma path
  obtain ⟨ext,eq⟩ := accept state sz wt sigma path
  have linOk := hl u (fun h => out (.inr (.inl h))) _ _ _ t.lin _ h.lin old held
    (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  have foldProof := hf u (fun h => out (.inr (.inr h))) _ _ _ t.fold _ h.fold
  dsimp only [commits,later,Fin.tail_cons,Fin.cons_zero] at foldProof
  rw [h.mid] at foldProof
  have foldOk := foldProof old held (values profile s t v) t.beta (mask pe old (ve profile s t v)) ext
  refine ⟨ext,eq,?_⟩
  exact consistent b e (s.other (t.b ++ t.gap') (back profile s.plan s.C v)) t.z t.g
    ext.base valid nz eq linOk foldOk

end
end FormalProof4FHE.HasteBoots.WhirLedgerTransfer
