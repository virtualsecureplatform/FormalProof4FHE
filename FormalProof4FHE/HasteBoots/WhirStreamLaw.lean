module
public import FormalProof4FHE.HasteBoots.WhirExtractionReplay

@[expose] public section
/-! A single input-indexed byte stream supplies all reachable observations. -/
namespace FormalProof4FHE.HasteBoots.WhirStreamLaw
noncomputable section
open MeasureTheory InputIndexedOracle WhirExtractionReplay

abbrev Address := Input × ℕ
abbrev Responses := Address → InputIndexedOracle.Byte

def single : Measure Responses := Measure.infinitePi (fun _ : Address => byteLaw)

def addr : Coordinate → Address
  | .inl x => x
  | .inr p => (p.1, p.2.val)

/-- The auxiliary digest coordinates alias the same first 64 bytes. -/
def expand (s : Responses) : World := fun c => s (addr c)

theorem measurable_expand : Measurable expand := by
  apply Measurable.of_eval
  intro c
  exact measurable_pi_apply (addr c)

theorem cylinder (cs : Finset Coordinate) (w : World)
    (only : ∀ c ∈ cs, ∃ x, c = .inl x) :
    (single.map expand) (assignment cs w) = (256 : ENNReal)⁻¹ ^ cs.card := by
  have back (c) (hc : c ∈ cs) : Sum.inl (addr c) = c := by
    obtain ⟨x,rfl⟩ := only _ hc
    rfl
  have inj : Set.InjOn addr ↑cs := by
    intro a ha b hb e
    exact (back _ ha).symm.trans ((congrArg Sum.inl e).trans (back _ hb))
  have pre : expand ⁻¹' assignment cs w =
      Set.pi ↑(cs.image addr) (fun a => {w (.inl a)}) := by
    ext s
    change (∀ c ∈ cs, s (addr c) = w c) ↔ ∀ a ∈ cs.image addr, s a = w (.inl a)
    constructor
    · intro h a ha
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
      rw [back c hc]
      exact h c hc
    · intro h c hc
      simpa only [back c hc] using h (addr c) (Finset.mem_image_of_mem _ hc)
  rw [Measure.map_apply measurable_expand (assignment_measurable _ _), pre, single,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [byte_mass, Finset.card_image_of_injOn inj]

theorem single_zero {S R : Type} (st : S → OracleMachine.Command S R) (s₀ : S) (b : ℕ) :
    excess st s₀ b (single.map expand) = 0 :=
  limited st s₀ b _ fun cs w only _ => cylinder cs w only

end
end FormalProof4FHE.HasteBoots.WhirStreamLaw
