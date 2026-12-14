module
public import FormalProof4FHE.HasteBoots.WhirCarrySchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirFirstCache
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirForkExecution (Passed)
open WhirForkVerifier (Wire Output stage inst verify)
open WhirForkPath (Public)
open WhirSharedMachine (history)
open WhirSharedSumcheck (etaTag)
open WhirGateLoop (receipt)
open WhirCacheAgreement (oldAt All risk)
open WhirMultiProof (Collision)
open WhirMerkleCache (cache)
open WhirAuxMask (Opens)
open WhirAuxFork (Parent child)
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

theorem collision :
    law {w | Collision (cache step start q w)} ≤ WhirSeedOrder.risk q := by
  have cap := WhirMerkleCache.bound step start q (fun _ _ => ∅) q 0 le_rfl
    (by simp [WhirMerkleCache.chosen])
  refine (measure_mono (fun _ h => Or.inl h)).trans (cap.trans ?_)
  unfold WhirSeedOrder.risk
  rw [max_eq_left (Nat.zero_le _)]

open WhirMultiProof (Safe)
open WhirMerkleCache (safety)
open WhirCacheAgreement (probe_prefix)
open WhirSharedMachine (shared)
open WhirAuxMask (readRoot)
open Finset
open scoped Classical

theorem smaller : WhirSeedOrder.risk q ≤ risk q := by
  unfold WhirSeedOrder.risk risk
  apply mul_le_mul_of_nonneg_left _ bot_le
  by_cases zero : q = 0
  · simp [zero]
  have le : (1 : ENNReal) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have big : (q : ENNReal) ≤ (max q (2^16) : ℕ) := by exact_mod_cast le_max_left q (2^16)
  exact (ENNReal.div_le_div_right big _).trans (le_mul_of_one_le_left bot_le le)

def cost (q : ℕ) := WhirForkCache.budget q + (risk q + WhirSeedOrder.risk q)


theorem bound : cost q ≤ WhirAnswerCache.cost q :=
  add_le_add le_rfl (add_le_add le_rfl (smaller q))

theorem numeric (hq : q ≤ 2^128) :
    cost q ≤ 2 * ((q : ENNReal) * (1 / 2^254)) := by
  have small := smaller q
  have four := WhirCacheAgreement.numeric q hq
  have cap : cost q ≤ (risk q + risk q + 4 * risk q) + (risk q + risk q) :=
    add_le_add (add_le_add (add_le_add small small) le_rfl) (add_le_add le_rfl small)
  refine cap.trans ?_
  rw [show risk q + risk q + 4 * risk q + (risk q + risk q) = 2 * (4 * risk q) by ring]
  exact mul_le_mul_of_nonneg_left four bot_le

variable (pr : Digest)

theorem protect :
    ∃ exc : Set World, law exc ≤ risk q ∧ ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed pr etaTag pre post z (shared u) (history step q start u).2 →
      Safe (oldAt step start q pr etaTag pre u) (cache step start q u) (readRoot pre) 15 := by
  let choose := fun h => readRoot (WhirRowReplay.select pr etaTag step h)
  let e (i : Fin q) := {u | ¬ Safe (cache step start i u) (cache step start q u)
    (choose (history step i start u)) 15}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have each (i : Fin q) : law (e i) ≤ (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
      refine (safety step start i q 15 i.isLt.le (fun h _ => choose h)).trans ?_
      apply mul_le_mul_of_nonneg_left _ bot_le
      apply ENNReal.div_le_div_right
      exact_mod_cast max_le_max i.isLt.le (by decide : 2^(15+1)-1 ≤ 2^16)
    simpa only [WhirCacheAgreement.risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => each i)
  intro u out pre post z done
  obtain ⟨i,hp,eq⟩ := probe_prefix step start q pr etaTag pre u
    (WhirGamma.completed_observed step start pr q done).1
  by_contra h
  apply out
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  simp only [e,choose,Set.mem_ofPred_eq,hp,← eq]
  exact h

variable {n m k : ℕ} [NeZero k] (pub : Public n m k)

theorem sound :
    ∃ exc : Set World, law exc ≤ cost q ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (fuel : ℕ) (o : Output k),
        Passed w (history step q start w).2 (verify pr pub a p fuel) o →
        let old := oldAt step start q pr etaTag o.preEta w
        let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
        let final := cache step start q w
        All i.commitments old final ∧ Safe old final i.maskRoot 15 ∧ ¬ Collision final := by
  obtain ⟨e,se,he⟩ := WhirForkCache.sound pr pub.ctx step start q
  obtain ⟨f,sf,hf⟩ := protect step start q pr
  let c := {w | Collision (cache step start q w)}
  refine ⟨e ∪ (f ∪ c),(measure_union_le _ _).trans
    (add_le_add se ((measure_union_le _ _).trans (add_le_add sf (collision step start q)))),?_⟩
  intro w out a p fuel o pass old i final
  obtain ⟨ne,rest⟩ := not_or.mp out
  obtain ⟨nf,nc⟩ := not_or.mp rest
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a p step start q pass
  have pref : (child pr a w).input <+: o.preEta := by
    rw [← h.initial,← h.key]
    exact (List.prefix_append _ _).trans ((receipt h.path.first).2.trans
      ((List.prefix_append _ _).trans ((receipt h.path.second).2.trans
        ((List.prefix_append _ _).trans ((receipt h.path.third).2.trans (List.prefix_append _ _))))))
  have eta := h.path.fourth
  rw [h.key] at eta
  have held := (he w ne a h.forked _ _ _ _ pref eta).2
  have mask := hf w nf _ _ _ eta
  have root : WhirAuxMask.readRoot o.preEta = i.maskRoot := by
    rw [← h.key,h.framed,WhirSharedPath.suffix,← List.append_assoc,WhirAuxMask.read_root]
  rw [root] at mask
  exact ⟨held,mask,nc⟩
end
end FormalProof4FHE.HasteBoots.WhirFirstCache
