module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePrice
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteReceipt

@[expose] public section
/-! Account for both main histories and the auxiliary proof with a single shared nonce event. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteBundle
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
open WhirHonestCompleteJoint (Range calls candidates sample)
open WhirHonestCompleteClear (Safe risk bound)
open WhirSharedMachine (history)
open WhirHonestMining (Good)
open OracleProgram (Program)
noncomputable section

variable (p : Plan) (r : Request) (ok : r.table.ready = true) (l : Layout)


variable {A B : Type} (left : Program A) (right : Program B)

def clear {C : Type} (program : Program C) (w : World) := Safe p.base.d p.base.fuel w
  (history OracleProgramMachine.step (2^46) program w).2

theorem numeric (h : Range p r ok l) :
    (risk p.base.fuel (2^46) + risk p.base.fuel (2^46)) +
    (sampling (base r ok) r.layout + WhirHonestEtaCompletion.risk (aux p) l p.base) ≤ 1 / 2^128 := by
  unfold sampling
  rw [h.same]
  have le := WhirHonestCompletePrice.numeric p.base.fuel (calls r ok) (candidates r ok)
    (WhirHonestDrawRisk.limit p.base.fuel (WhirHonestFourRoots.budget l) p.base.k)
    (2^47) _ (2^46) h.fuel h.space h.charge ((smaller l p.base (bits p)).trans h.small) le_rfl
    (WhirHonestCompletionLimit.distinct (aux p)) le_rfl
  exact (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add
    (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.mpr h.small) le_rfl)) le_rfl)))).trans le

theorem joint (t : TripleFor p) (s : Space p t) (e : Envelope p t)
    (h : Header) (a b d : Memory) (v : ℕ → K) (range : Range p r ok l)
    (good : World → Prop)
    (valid : ∀ w, sampled r ok w → ready p t s e h l a b d w)
    (pass : ∀ w, clear p left w → clear p right w → sampled r ok w →
      produced p t s e h l a b d v w → Good (bits p) 267 w → good w) :
    law {w | ¬ good w} ≤ 1 / 2^128 := by
  have packet := WhirHonestCompleteMine.sharedSearch (aux p) l (compiled p t s)
    (attachHeader p t e h) a b d v range.early (difficulty p)
    (Nat.lt_of_lt_of_le (by decide : 0 < 9) range.fuel)
  have main := (measure_union_le _ _).trans (add_le_add
    (bound p.base.d p.base.fuel OracleProgramMachine.step left (2^46))
    (bound p.base.d p.base.fuel OracleProgramMachine.step right (2^46)))
  have other := (measure_union_le _ _).trans (add_le_add (sample p r ok l range) packet)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add main other).trans (numeric p r ok l range)))
  intro w no
  by_cases h1 : clear p left w
  · by_cases h2 : clear p right w
    · by_cases hit : sampled r ok w
      · exact Or.inr (Or.inr ⟨valid w hit,fun made => no (pass w h1 h2 hit made.1 made.2)⟩)
      · exact Or.inr (Or.inl hit)
    · exact Or.inl (Or.inr h2)
  · exact Or.inl (Or.inl h1)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteBundle
