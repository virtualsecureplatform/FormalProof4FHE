module
public import FormalProof4FHE.HasteBoots.WhirForkVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAnswerCache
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
    law {w | Collision (cache step start q w)} ≤ risk q := by
  have cap := WhirMerkleCache.bound step start q (fun _ _ => ∅) q 0 le_rfl
    (by simp [WhirMerkleCache.chosen])
  refine (measure_mono (fun _ h => Or.inl h)).trans (cap.trans ?_)
  unfold risk
  rw [max_eq_left (Nat.zero_le _)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  by_cases zero : q = 0
  · simp [zero]
  have le : (1 : ENNReal) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have big : (q : ENNReal) ≤ (max q (2^16) : ℕ) := by exact_mod_cast le_max_left q (2^16)
  exact (ENNReal.div_le_div_right big _).trans (le_mul_of_one_le_left bot_le le)

def cost (q : ℕ) := WhirForkCache.budget q + (risk q + risk q)

theorem numeric (hq : q ≤ 2^128) :
    cost q ≤ 3 * ((q : ENNReal) * (1 / 2^254)) := by
  have two : risk q + risk q ≤ (q : ENNReal) * (1 / 2^254) := by
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ENNReal) ≤ 4) bot_le).trans
      (WhirCacheAgreement.numeric q hq)
  refine (add_le_add (WhirForkCache.numeric q hq) two).trans_eq ?_
  ring

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)

theorem sound :
    ∃ exc : Set World, law exc ≤ cost q ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (fuel : ℕ) (o : Output k),
        Passed w (history step q start w).2 (verify pr pub a p fuel) o →
        let old := oldAt step start q pr etaTag o.preEta w
        let i := inst pub a p (stage pub a p o.batch o.lin o.fold) o.beta
        let final := cache step start q w
        All i.commitments old final ∧ Opens old final i.maskRoot ∧ ¬ Collision final := by
  obtain ⟨e,se,he⟩ := WhirForkCache.sound pr pub.ctx step start q
  obtain ⟨f,sf,hf⟩ := WhirAuxMask.protect step start q pr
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
end FormalProof4FHE.HasteBoots.WhirAnswerCache
