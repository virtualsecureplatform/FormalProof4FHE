module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCollect

@[expose] public section
/-! Bound the union of collector sampling failure and honest packet failure under one oracle law. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteJoint
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestCompleteBinding (Space Envelope attachHeader compiled)
open WhirHonestCompletePacket (aux ready produced)
open WhirHonestCompleteDirect (bits difficulty)
open WhirHonestCompleteLimit (limit smaller)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestQueryCover (cover included)
open WhirHonestFixedSampling (commands)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestQueryBounds (sampling)
open WhirHonestStreamDesign (Request)
open WhirHonestHeader (Header)
open WhirHonestLayout (Layout)
open WhirHonestParent (Early)
open WhirOtp (Memory)
open WhirGoldFour (K)
noncomputable section

variable (p : Plan) (r : Request) (ok : r.table.ready = true) (l : Layout)

abbrev calls := commands r.layout (fixed (base r ok))
abbrev candidates := (cover (fixed (base r ok)) (plans (base r ok))).card

structure Range : Prop where
  first : FirstOnly r.layout
  early : Early l
  fuel : 9 ≤ p.base.fuel
  same : (base r ok).c.fuel = p.base.fuel
  space : calls r ok * candidates r ok ≤ 2^127
  charge : calls r ok ≤ 2^47
  small : limit l p.base (bits p) ≤ 2^47

theorem sample (h : Range p r ok l) :
    law {w | ¬ sampled r ok w} ≤ sampling (base r ok) r.layout := by
  let i := base r ok
  have pos : 0 < (fixed i).base.fuel :=
    (show 0 < i.c.fuel by rw [show i.c.fuel = p.base.fuel from h.same]; exact lt_of_lt_of_le (by decide) h.fuel)
  exact WhirHonestQuerySampling.bound (fixed i) (plans i) (space i) r.advice.aux r.layout r.fields
    h.first pos (cover _ _) (included _ _)

theorem numeric (h : Range p r ok l) :
    sampling (base r ok) r.layout + WhirHonestEtaCompletion.risk (aux p) l p.base ≤ 1 / 2^128 := by
  unfold sampling
  rw [h.same]
  have bound := WhirHonestCompletionPrice.numeric p.base.fuel (calls r ok) (candidates r ok)
    (WhirHonestDrawRisk.limit p.base.fuel (WhirHonestFourRoots.budget l) p.base.k)
    (2^47) _ h.fuel h.space h.charge ((smaller l p.base (bits p)).trans h.small) le_rfl
    (WhirHonestCompletionLimit.distinct (aux p))
  exact (add_le_add le_rfl (add_le_add le_rfl (add_le_add
    (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.mpr h.small) le_rfl)) le_rfl))).trans bound

theorem joint (t : TripleFor p) (s : Space p t) (e : Envelope p t)
    (h : Header) (a b d : Memory) (v : ℕ → K) (range : Range p r ok l)
    (good : World → Prop)
    (valid : ∀ w, sampled r ok w → ready p t s e h l a b d w)
    (pass : ∀ w, sampled r ok w → produced p t s e h l a b d v w → good w) :
    law {w | ¬ good w} ≤ 1 / 2^128 := by
  have packet := WhirHonestCompleteMine.failure (aux p) l (compiled p t s)
    (attachHeader p t e h) a b d v range.early (difficulty p)
    (Nat.lt_of_lt_of_le (by decide : 0 < 9) range.fuel)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (sample p r ok l range) packet).trans (numeric p r ok l range)))
  intro w no
  by_cases hit : sampled r ok w
  · exact Or.inr ⟨valid w hit,fun made => no (pass w hit made)⟩
  · exact Or.inl hit

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteJoint
