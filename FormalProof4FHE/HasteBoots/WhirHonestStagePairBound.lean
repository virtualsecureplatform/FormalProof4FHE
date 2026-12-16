module
public import FormalProof4FHE.HasteBoots.WhirHonestStagePrefix

@[expose] public section
/-! Adaptive gamma and beta use a fixed bound on the two degrees.
Their queries, payload parser and stage weights may depend on selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStagePairBound
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageTrial (Plan Clean Active gammaPlan betaPlan betaTag)
open WhirStageWire (parser back builder)
open WhirLiftPhysical (tag)
open WhirStageReader (Spec planAt)
open WhirLiftCache (Groups)
open WhirOodBinding (Config)
open WhirHonestAdaptiveStage (protect Fresh)
open WhirLifetimeSearch (path)
open WhirGroundQueries (answer)
noncomputable section

variable {X S R : Type} {g r a p h t : ℕ} (pick : OracleProgram.Program X)
    (groups : WhirDeltaParent.Parent → Groups g r)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) (cfg : Config 15 2 13 106 a)

def degree (s : Spec p r) := (s.book.parts s.j).degree

def Correct (s : Spec p r) (w : World) :=
  Active (parser s.book s.j) →
    Clean groups (gammaPlan (parser s.book s.j)) step start q pr ctx index cfg tag w ∧
    Clean groups (betaPlan (back s.shape pr) (builder pr s.book)) step start q pr ctx index cfg betaTag w

private def align (eq : h = t) (s : Plan r h) : Plan r t := eq ▸ s

private theorem restore {label : Input} {s : Plan r h} (eq : h = t) {w : World}
    (ok : Clean groups (align eq s) step start q pr ctx index cfg label w) :
    Clean groups s step start q pr ctx index cfg label w := by
  subst t
  exact ok

theorem bound {width : X → ℕ} (choose : ∀ x, Spec (width x) r)
    (left : ∀ x, degree (choose x) = h) (right : ∀ x, (choose x).t = t)
    (hq : q ≤ 2^128) (hg : g ≤ 2^64) :
    ∃ e : Set World, law e + (q : ENNReal) * (1 / 2^183) ≤ q * (1 / 2^135 : ENNReal) ∧
      ∀ w ∉ e, (path pick w).length ≤ q → Fresh pick pr tag w → Fresh pick pr betaTag w →
        (planAt (choose (answer pick w)) pr).DegreeBound →
        Correct groups step start q pr ctx index cfg (choose (answer pick w)) w := by
  by_cases size : h + t ≤ 2^48
  · obtain ⟨e,se,he⟩ := protect pick groups (fun x =>
      align (left x) (gammaPlan (parser (choose x).book (choose x).j))) step start q pr ctx index cfg tag
    obtain ⟨f,sf,hf⟩ := protect pick groups (fun x =>
      align (right x) (betaPlan (back (choose x).shape pr) (builder pr (choose x).book)))
      step start q pr ctx index cfg betaTag
    refine ⟨e ∪ f,(add_le_add ((measure_union_le _ _).trans (add_le_add se sf)) le_rfl).trans
      (WhirStageTrial.numeric q g r h t hq hg (.inr size)),?_⟩
    intro w out le fg fb _ _
    exact ⟨restore groups step start q pr ctx index cfg (left _) (he w (fun h => out (.inl h)) le fg),
      restore groups step start q pr ctx index cfg (right _) (hf w (fun h => out (.inr h)) le fb)⟩
  · refine ⟨∅,?_,?_⟩
    · rw [measure_empty,zero_add]
      exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_left
        (pow_le_pow_right₀ (by norm_num) (by decide : 135 ≤ 183)) _) bot_le
    intro w _ _ _ _ fit live
    have ok : degree (choose (answer pick w)) + (choose (answer pick w)).t ≤ 2^48 :=
      fit.active live
    rw [left,right] at ok
    exact (size ok).elim

end
end FormalProof4FHE.HasteBoots.WhirHonestStagePairBound
