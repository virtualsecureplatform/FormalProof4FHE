module
public import FormalProof4FHE.HasteBoots.HayateSplice

@[expose] public section
/-!
# Arbitrary finite auxiliary bytes

Give the prover a fixed finite collection of byte coordinates
outside the verifier's response prefixes. Repetition is allowed.
The prover may use them in its initial state and throughout the
circuit. A pointwise bound for every fixing of these bytes also
holds when they come from the same ideal world.
-/
namespace FormalProof4FHE.HasteBoots.HayateExtra

open InputIndexedOracle (Input Byte Coordinate World law)
open HayateProfiles (Tape)
open HayateLaw (coord table)
open HayateSplice (splice)
open MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 22000

variable {I U : Type} (enc : I ↪ Input) (extra : U → Coordinate)

def core (c : Coordinate) : Bool := decide (∃ i, coord enc i = c)

def Other := ∀ u i, coord enc i ≠ extra u

theorem table_eq (w v : World) :
    table enc (splice (core enc) (w,v)) = table enc v := by
  funext i j
  change splice (core enc) (w,v) (coord enc (i,j)) = v (coord enc (i,j))
  rw [splice,core,ite_eq_left (decide_eq_true (show ∃ x, coord enc x = coord enc (i,j) from ⟨_,rfl⟩))]

theorem extra_eq (away : Other enc extra) (w v : World) :
    (splice (core enc) (w,v)) ∘ extra = w ∘ extra := by
  funext u
  have no : ¬ ∃ i, coord enc i = extra u := by rintro ⟨i,hi⟩; exact away u i hi
  simp only [Function.comp_apply,splice,core,decide_eq_true_eq,ite_eq_right no]

variable [Fintype I] [Fintype U] (f : (U → Byte) → (I → Tape) → ℝ)

theorem integrable :
    Integrable (fun w : World => f (w ∘ extra) (table enc w)) law := by
  let h : World → (U → Byte) × (I → Tape) := fun w => (w ∘ extra,table enc w)
  have mh : Measurable h := by
    unfold h table InputIndexedOracle.shake
    fun_prop
  let g := Function.uncurry f
  have int : Integrable g (law.map h) := Integrable.of_finite
  exact int.comp_measurable mh

theorem average (away : Other enc extra) :
    (∫ w : World, f (w ∘ extra) (table enc w) ∂law) =
      ∫ w : World, ∫ v, f (w ∘ extra) (table enc v) ∂law ∂law := by
  rw [HayateSplice.split (core enc) (integrable enc extra f)]
  simp only [table_eq,extra_eq _ _ away]

theorem bound (away : Other enc extra) {ε : ℝ}
    (ok : ∀ c, (∫ v, f c (table enc v) ∂law) ≤ ε) :
    (∫ w : World, f (w ∘ extra) (table enc w) ∂law) ≤ ε := by
  refine HayateSplice.bound (core enc) (integrable enc extra f) ?_
  intro w
  simp only [table_eq,extra_eq _ _ away]
  exact ok _

end
end FormalProof4FHE.HasteBoots.HayateExtra
