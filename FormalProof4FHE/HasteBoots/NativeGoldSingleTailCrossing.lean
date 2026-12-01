module
public import FormalProof4FHE.HasteBoots.NativeGoldTailSource
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
@[expose] public section

/-! A false initial tail claim and a truthful terminal force a crossing at
one original completed round. All preceding pairs fold the same source;
the selected prior and next vectors are the actual recorded vectors. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing
open NativeGoldTailSource (Truth tables step)
open NativeGoldPackedZeroVerifier (CompletedRound Subclaim)
open NativeGoldPackedZeroProgress (Chain)
open NativeGoldPackedZeroWire (Proof Instance)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeFields (Goldilocks)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
noncomputable section

def Crossing {Factor Term : Type} [Fintype Term] (arity : Term → ℕ) (coefficient : Term → Goldilocks)
    (indices : (term : Term) → Fin (arity term) → Factor) (width : ℕ) (entries : List CompletedRound)
    (source : Factor → ℕ → Fin width → Goldilocks) : Prop :=
  ∃ front entry back, entries = front++entry::back ∧
    ¬Truth arity coefficient indices width (back.length+1) (tables width (front.map CompletedRound.pair) source) entry.priorExpected ∧
    Truth arity coefficient indices width back.length
      (fun factor => step width entry.pair (tables width (front.map CompletedRound.pair) source factor)) entry.expected

theorem chain_crossing {Factor Term : Type} [Fintype Term] (arity : Term → ℕ) (coefficient : Term → Goldilocks)
    (indices : (term : Term) → Fin (arity term) → Factor) (proof : Proof) (width index : ℕ)
    (prior expected : List (List GoldWord)) (entries : List CompletedRound)
    (chain : Chain proof width index prior entries expected) (source : Factor → ℕ → Fin width → Goldilocks)
    (wrong : ¬Truth arity coefficient indices width entries.length source prior)
    (terminal : Truth arity coefficient indices width 0 (tables width (entries.map CompletedRound.pair) source) expected) :
    Crossing arity coefficient indices width entries source := by
  classical
  induction entries generalizing index prior source with
  | nil =>
      change expected = prior at chain
      exact False.elim (wrong (chain ▸ terminal))
  | cons entry rest ih =>
      rcases chain with ⟨linked,_,later⟩
      let next := fun factor => step width entry.pair (source factor)
      by_cases healed : Truth arity coefficient indices width rest.length next entry.expected
      · refine ⟨[],entry,rest,rfl,?_,healed⟩
        change ¬Truth arity coefficient indices width (rest.length+1) source entry.priorExpected
        rw [linked]
        exact wrong
      · have final : Truth arity coefficient indices width 0 (tables width (rest.map CompletedRound.pair) next) expected := terminal
        obtain ⟨front,selected,back,ordered,before,after⟩ := ih (index+1) entry.expected later next healed final
        refine ⟨entry::front,selected,back,by rw [ordered]; rfl,?_,?_⟩
        · exact before
        · exact after

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .finished output) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
      ∃ draw first claim points, ∃ _facts : NativeGoldSingleFirstData.Facts world shape proof machine draw first claim points,
        ∀ source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks,
          ¬Truth (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
            shape.width.val machine.rounds.length source [claim] →
          Truth (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
            shape.width.val 0 (tables shape.width.val (machine.rounds.map CompletedRound.pair) source) machine.state.expected →
          Crossing (fun term => arity shape term+1) (coefficient shape) (PackedZeroFirst.reducedIndices (arity shape) (factorIndex shape admitted))
            shape.width.val machine.rounds source := by
  obtain ⟨info,metadata,admitted,contract⟩ := NativeGoldSingleFirstMeaning.initialized parent shape proof fuel world output finished
  obtain ⟨draw,first,claim,points,facts,_⟩ := contract
  refine ⟨info,metadata,admitted,draw,first,claim,points,facts,?_⟩
  intro source wrong terminal
  exact chain_crossing _ _ _ _ _ 0 _ _ _ facts.chain source wrong terminal

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing
