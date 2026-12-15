module
public import FormalProof4FHE.HasteBoots.WhirHonestDeepFields

@[expose] public section
/-! Separate the data shared by every tail from the two deep values. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestResolved
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch pre read)
open WhirHonestStageInputs (Prover)
open WhirHonestStageRun (Emitted Written)
open WhirHonestStageArithmetic (leaves)
open WhirHonestPointers (Plan Routed top)
open WhirHonestDeepFields (Fits fitted Regular)
open WhirHonestCodeword (Slots tails Bounded word)
open WhirJointList (Bundle)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {spec : Spec d.shape.extra r} (pr : Digest) (fuel : ℕ) (a : Memory)
    (b : Branch c d spec) (x : Plan s r) {w : World} {obs : List Observation}

def batch := read spec pr (pre spec b.payload)

def prover : Prover s r := ⟨x,fitted x.v (batch pr b)⟩

structure Fields (world : World) (history : List Observation) : Prop where
  desc : x.desc = WhirGkrBooks.schema d
  layout : Routed x b
  emitted : Emitted pr fuel a b (prover pr b x) world history
  bank : d.bank.masked = WhirHonestPhysical.bank a b x.v
  evals : ∃ flags, c.stage.top.evals = top x a c.stage.draws flags
  fractions : ∀ i, WhirHonestFractionWords.Written i c a
  levels : WhirHonestLevels.Written c a (leaves b (prover pr b x))

theorem attach (h : Fields pr fuel a b x w obs) (z : Bundle r)
    (ok : let y := batch pr b
          y.deep = WhirHonestDeep.deep 18 y.alpha x.v z) :
    Written pr fuel a b ⟨x,z⟩ w obs :=
  ⟨h.desc,h.layout,⟨h.emitted.sampled,h.emitted.reads⟩,ok,h.bank,h.evals,h.fractions,h.levels⟩

theorem written (h : Fields pr fuel a b x w obs) (fit : Fits x.v (batch pr b)) :
    Written pr fuel a b (prover pr b x) w obs :=
  attach pr fuel a b x h _ (WhirHonestDeepFields.realize _ _ fit)

theorem exact_branch :
    (∃ z, Written pr fuel a b ⟨x,z⟩ w obs) ↔
      Fields pr fuel a b x w obs ∧ Fits x.v (batch pr b) := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨⟨h.desc,h.layout,⟨h.emitted.sampled,h.emitted.reads⟩,h.bank,h.evals,
      h.fractions,h.levels⟩,WhirHonestDeepFields.necessary _ _ z h.deep⟩
  · exact fun ⟨h,fit⟩ => ⟨_,written pr fuel a b x h fit⟩

theorem regular (h : Fields pr fuel a b x w obs) (ok : Regular (batch pr b)) :
    Written pr fuel a b (prover pr b x) w obs :=
  written pr fuel a b x h (WhirHonestDeepFields.regular _ _ ok)

theorem bound_word (slots : Slots) :
    let y := batch pr b
    (∃ z, Bounded z ∧ word x.v z = y.word ∧ Written pr fuel a b ⟨x,z⟩ w obs) ↔
      Fields pr fuel a b x w obs ∧ word x.v (tails slots x.v y.word) = y.word ∧
        y.deep = WhirHonestSampledDeep.compute slots x.v y.word y.alpha := by
  intro y
  have eq := WhirHonestSampledDeep.full slots x.v y.word y.alpha y.deep
  constructor
  · rintro ⟨z,bd,enc,h⟩
    exact ⟨((exact_branch pr fuel a b x).mp ⟨z,h⟩).1,eq.mp ⟨z,bd,enc,h.deep⟩⟩
  · rintro ⟨h,ok⟩
    obtain ⟨z,bd,enc,vals⟩ := eq.mpr ok
    exact ⟨z,bd,enc,attach pr fuel a b x h z vals⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestResolved
