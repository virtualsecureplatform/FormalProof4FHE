module
public import FormalProof4FHE.HasteBoots.HayateLaw
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
/-!
# Averaging over the unused coordinates of the ideal XOF

Take independent copies of the ideal byte world. At each
coordinate use a fixed choice of the first or second copy.
The resulting world has the original law, including all
coordinates outside the finite part used by verification.
-/
namespace FormalProof4FHE.HasteBoots.HayateSplice

open InputIndexedOracle (Byte World Coordinate byteLaw law)
open MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

variable (pick : Coordinate → Bool)

def splice (z : World × World) : World := fun i => if pick i then z.2 i else z.1 i

theorem measurable : Measurable (splice pick) := by
  apply Measurable.of_eval
  intro i
  simp only [splice]
  split <;> fun_prop

def double : Measure (Bool → World) :=
  Measure.infinitePi (fun _ : Bool => law)

instance : IsProbabilityMeasure double := by unfold double; infer_instance

def select (z : Bool → World) : World := fun i => z (pick i) i

theorem coordinates : double.map (select pick) = law := by
  let x : Coordinate → (Bool → World) → Byte := fun i z => z (pick i) i
  have mx : ∀ i, Measurable (x i) := by intro i; unfold x; fun_prop
  have all : iIndepFun (fun (p : Bool × Coordinate) (z : Bool → World) => z p.1 p.2) double :=
    iIndepFun_uncurry_infinitePi' (X := fun _ _ v => v) (fun _ _ => byteLaw)
      (fun _ _ => measurable_id)
  have ind : iIndepFun x double :=
    all.precomp (g := fun i => (pick i,i)) (fun _ _ h => (Prod.mk.inj h).2)
  change double.map (fun z i => x i z) = _
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map mx).mp ind]
  unfold law
  congr 1
  funext i
  change double.map ((fun w : World => w i) ∘ (fun z => z (pick i))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),double,
    Measure.infinitePi_map_eval,law,Measure.infinitePi_map_eval]

theorem preserves : MeasurePreserving (splice pick) (law.prod law) law := by
  let pair : (Bool → World) → World × World := fun z => (z false,z true)
  have eq : double.map pair = law.prod law :=
    Measure.infinitePi_map_eval_prod (P := fun _ : Bool => law) (by decide : false ≠ true)
  have same : (splice pick) ∘ pair = select pick := by
    funext z i
    simp only [Function.comp_apply,splice,pair,select]
    cases pick i <;> rfl
  refine ⟨measurable pick,?_⟩
  rw [← eq,Measure.map_map (measurable pick) (by unfold pair; fun_prop),same,coordinates]

variable {loss : World → ℝ} (h : Integrable loss law)
include h

theorem split : (∫ z, loss z ∂law) =
    ∫ w, ∫ u, loss (splice pick (w,u)) ∂law ∂law := by
  have q := (preserves pick).integrable_comp_of_integrable h
  have eq : (∫ z, loss z ∂(law.prod law).map (splice pick)) =
      ∫ z, loss (splice pick z) ∂law.prod law :=
    integral_map (measurable pick).aemeasurable (by rw [(preserves pick).map_eq]; exact h.1)
  rw [(preserves pick).map_eq] at eq
  exact eq.trans (integral_prod _ q)

theorem bound {ε : ℝ} (ok : ∀ w, (∫ u, loss (splice pick (w,u)) ∂law) ≤ ε) :
    (∫ w, loss w ∂law) ≤ ε := by
  rw [split pick h]
  have q := (preserves pick).integrable_comp_of_integrable h
  refine (integral_mono q.integral_prod_left (integrable_const ε) ok).trans ?_
  simp

end
end FormalProof4FHE.HasteBoots.HayateSplice
