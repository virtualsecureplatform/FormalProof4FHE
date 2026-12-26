module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalDomain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalPartition

open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt coins dist)
open WhirDynamicGame (Realization)
open WhirDynamicFiber (iid)
open WhirConcreteV13Encoding (slot salt)
open WhirDynamicSecurity (experiment realize)
open WhirMultiDomains (tag key tapes)
open WhirConcreteV13ClassicalDomain
open scoped Classical
noncomputable section

variable {n : ℕ} (fit : n ≤ 2^64)

/-- Swap the two copies of a coordinate exactly on a valid session frame. -/
def index (p : Bool × Coordinate) : Bool × Coordinate :=
  (if route fit (input p.2) = none then p.1 else !p.1,p.2)

theorem twice (p : Bool × Coordinate) : index fit (index fit p) = p := by
  rcases p with ⟨b,c⟩
  by_cases h : route fit (input c) = none <;> simp [index,h]

def swap (p : World × World) := (outside fit p.2 p.1,inside fit p.2 p.1)

theorem independent : MeasurePreserving (swap fit) (law.prod law) (law.prod law) := by
  let f := fun (w : World) (i : Bool × Coordinate) => w (key (index fit i))
  let g := MeasurableEquiv.curry Bool Coordinate Byte
  let h := fun p : Bool → World => (p false,p true)
  have mf : Measurable f := by unfold f; fun_prop
  have mh : Measurable h := by unfold h; fun_prop
  have first : law.map f = Measure.infinitePi (fun _ : Bool × Coordinate => byteLaw) := by
    exact Measure.map_infinitePi_infinitePi_of_inj
      (WhirMultiDomains.injective.comp (Function.LeftInverse.injective (twice fit)))
  have eq : swap fit ∘ tapes = h ∘ (g ∘ f) := by
    funext w
    apply Prod.ext <;> funext c
    · change outside fit (tapes w).2 (tapes w).1 c = w (key (index fit (false,c)))
      unfold outside index
      dsimp only
      split <;> rfl
    · change inside fit (tapes w).2 (tapes w).1 c = w (key (index fit (true,c)))
      unfold inside index
      dsimp only
      split <;> rfl
  have m : Measurable (swap fit) := by
    apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro c
    · change Measurable (fun x : World × World => outside fit x.2 x.1 c)
      unfold outside
      split <;> fun_prop
    · change Measurable (fun x : World × World => inside fit x.2 x.1 c)
      unfold inside
      split <;> fun_prop
  refine ⟨m,?_⟩
  calc
    (law.prod law).map (swap fit) = law.map (swap fit ∘ tapes) := by
      rw [← Measure.map_map m WhirMultiDomains.shared.measurable,WhirMultiDomains.shared.map_eq]
    _ = law.prod law := by
      rw [eq,← Measure.map_map mh (g.measurable.comp mf),← Measure.map_map g.measurable mf,first]
      unfold g
      rw [Measure.infinitePi_map_curry (fun (_ : Bool) (_ : Coordinate) => byteLaw)]
      exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool => law) (by decide : false ≠ true)

theorem unchanged (s : Fin n → Salt) (v u : World) :
    session fit (s,inside fit v u) = session fit (s,u) := by
  funext i
  apply Prod.ext
  · rfl
  funext r
  have no (b : Bool) (x : Input) : route fit (frame fit ⟨i,r,b,x⟩) ≠ none := by
    rw [decoded]; simp
  apply Prod.ext <;> funext c
  · rcases c with ⟨x,j⟩|⟨x,j⟩ <;> exact ite_eq_right (no false x)
  · rcases c with ⟨x,j⟩|⟨x,j⟩ <;> exact ite_eq_right (no true x)

theorem sessions : MeasurePreserving (session fit) (experiment n) (iid dist n) := by
  have snd : MeasurePreserving (@Prod.snd World World) (law.prod law) law :=
    measurePreserving_snd
  exact (WhirDynamicSecurity.shared (slot fit) salt).comp
    ((MeasurePreserving.id (iid coins n)).prod (snd.comp WhirMultiDomains.shared))

def extract (x : Raw n × World) := (outside fit x.2 x.1.2,session fit x.1)

theorem split : MeasurePreserving (extract fit) ((experiment n).prod law)
    (law.prod (iid dist n)) := by
  have prob : IsProbabilityMeasure (experiment n) := by unfold experiment iid; infer_instance
  let μ := iid coins n
  have a := ((MeasurePreserving.id μ).prod (independent fit)).comp
    (measurePreserving_prodAssoc μ law law)
  have b := (measurePreserving_prodAssoc μ law law).symm.comp a
  have c := ((Measure.measurePreserving_swap (μ := μ) (ν := law)).prod
    (MeasurePreserving.id law)).comp b
  have d := (measurePreserving_prodAssoc law μ law).comp c
  have e := ((MeasurePreserving.id law).prod (sessions fit)).comp d
  convert e using 1
  funext x
  exact congrArg (Prod.mk _) (unchanged fit x.1.1 x.2 x.1.2).symm
  rfl

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalPartition
