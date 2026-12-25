module
public import FormalProof4FHE.HasteBoots.InputIndexedOracle

@[expose] public section
/-! Both domains are views of a single byte oracle. The first input byte is
0 for registration and 1 for online requests, including all submissions. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiDomains
open InputIndexedOracle MeasureTheory
noncomputable section

def tag : Bool → Byte
  | false => 0
  | true => 1

def key : Bool × Coordinate → Coordinate
  | (b,.inl (x,i)) => .inl (tag b :: x,i)
  | (b,.inr (x,j)) => .inr (tag b :: x,j)

theorem injective : Function.Injective key := by
  rintro ⟨b,(⟨x,i⟩|⟨x,i⟩)⟩ ⟨c,(⟨y,j⟩|⟨y,j⟩)⟩
  all_goals cases b <;> cases c <;> simp [key,tag]

def tapes (w : World) : World × World :=
  (fun i => w (key (false,i)),fun i => w (key (true,i)))

theorem shared :
    MeasurePreserving tapes law (law.prod law) := by
  let f := fun (w : World) (i : Bool × Coordinate) => w (key i)
  let g := MeasurableEquiv.curry Bool Coordinate Byte
  let h := fun p : Bool → World => (p false,p true)
  have mf : Measurable f := by unfold f; fun_prop
  have mh : Measurable h := by unfold h; fun_prop
  have first : law.map f = Measure.infinitePi (fun _ : Bool × Coordinate => byteLaw) := by
    unfold law f
    rw [Measure.map_infinitePi_infinitePi_of_inj injective]
  have second := Measure.infinitePi_map_curry (fun (_ : Bool) (_ : Coordinate) => byteLaw)
  change MeasurePreserving (h ∘ (g ∘ f)) law (law.prod law)
  refine ⟨mh.comp (g.measurable.comp mf),?_⟩
  rw [← Measure.map_map mh (g.measurable.comp mf),← Measure.map_map g.measurable mf,first]
  unfold g
  rw [second]
  exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool => law) (by decide : false ≠ true)

theorem transfer (E : Set (World × World)) :
    law (tapes ⁻¹' E) ≤ (law.prod law) E := by
  exact shared.measure_preimage_le E

end
end FormalProof4FHE.HasteBoots.WhirMultiDomains
