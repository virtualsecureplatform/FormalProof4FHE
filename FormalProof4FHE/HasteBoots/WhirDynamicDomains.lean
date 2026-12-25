module
public import FormalProof4FHE.HasteBoots.WhirDynamicScript

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicDomains
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section
open WhirDynamicLocal (publish outage decoder)
open WhirDynamicScript
open WhirMultiInteraction (Budget)
open WhirMultiFeedback (check)
open WhirHonestStreamEightyPublic (correct)

open WhirDynamicFiber (iid)
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem each {f : A → B} (h : MeasurePreserving f μ ν) (n : ℕ) :
    MeasurePreserving (fun z i => f (z i)) (iid μ n) (iid ν n) := by
  refine ⟨by have := h.measurable; fun_prop,?_⟩
  unfold iid
  rw [← Measure.infinitePi_eq_pi,← Measure.infinitePi_eq_pi,
    Measure.infinitePi_map_pi _ (fun _ => h.measurable),h.map_eq]

theorem zipLaw (n : ℕ) :
    MeasurePreserving (fun z i => (z.1 i,z.2 i)) ((iid μ n).prod (iid ν n))
      (iid (μ.prod ν) n) := by
  have m : Measurable (fun z : (Fin n → A) × (Fin n → B) => fun i => (z.1 i,z.2 i)) := by
    fun_prop
  refine ⟨m,Eq.symm ?_⟩
  apply Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
    (fun _ => isPiSystem_prod) (fun _ => μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn)
  intro sets h
  change ∀ i, ∃ a : Set A, MeasurableSet a ∧ ∃ b : Set B, MeasurableSet b ∧ a ×ˢ b = sets i at h
  choose a ha b hb he using h
  have eq : sets = fun i => a i ×ˢ b i := funext fun i => (he i).symm
  rw [eq,Measure.map_apply m (MeasurableSet.pi Set.countable_univ
    (fun i _ => MeasurableSet.prod (ha i) (hb i)))]
  have pre : (fun z : (Fin n → A) × (Fin n → B) => fun i => (z.1 i,z.2 i)) ⁻¹'
      Set.univ.pi (fun i => a i ×ˢ b i) = Set.univ.pi a ×ˢ Set.univ.pi b := by
    ext
    simp [Set.mem_pi,forall_and]
  rw [pre,Measure.prod_prod,iid,iid,Measure.pi_pi,Measure.pi_pi]
  simp only [Measure.prod_prod,Finset.prod_mul_distrib]

variable {n k : ℕ} (code : Fin n ↪ (Fin k → Byte))

def frame : Fin n × Coordinate → Coordinate
  | (i,.inl (x,j)) => .inl (List.ofFn (code i) ++ x,j)
  | (i,.inr (x,j)) => .inr (List.ofFn (code i) ++ x,j)

theorem unique (i l : Fin n) (x y : Input)
    (h : List.ofFn (code i) ++ x = List.ofFn (code l) ++ y) : i = l ∧ x = y := by
  have e := congrArg (List.take k) h
  simp only [List.take_append,List.length_ofFn,Nat.sub_self,List.take_zero,List.append_nil,
    List.take_of_length_le (show (List.ofFn (code i)).length ≤ k by simp),
    List.take_of_length_le (show (List.ofFn (code l)).length ≤ k by simp)] at e
  have hi := code.injective (List.ofFn_injective e)
  subst l
  exact ⟨rfl,List.append_cancel_left h⟩

theorem inj : Function.Injective (frame code) := by
  rintro ⟨i,(⟨x,j⟩|⟨x,j⟩)⟩ ⟨l,(⟨y,m⟩|⟨y,m⟩)⟩
  all_goals simp only [frame,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq]
  · rintro ⟨h,rfl⟩
    obtain ⟨rfl,rfl⟩ := unique code i l x y h
    simp
  · intro h; cases h
  · intro h; cases h
  · rintro ⟨h,rfl⟩
    obtain ⟨rfl,rfl⟩ := unique code i l x y h
    simp

def splitWorld (w : World) (i : Fin n) : World := fun x => w (frame code (i,x))

theorem splitLaw : MeasurePreserving (splitWorld code) law (iid law n) := by
  let f := fun (w : World) (i : Fin n × Coordinate) => w (frame code i)
  let g := MeasurableEquiv.curry (Fin n) Coordinate Byte
  have mf : Measurable f := by unfold f; fun_prop
  change MeasurePreserving (g ∘ f) law _
  refine ⟨g.measurable.comp mf,?_⟩
  rw [← Measure.map_map g.measurable mf,iid,← Measure.infinitePi_eq_pi]
  unfold f law g
  rw [Measure.map_infinitePi_infinitePi_of_inj (inj code)]
  exact Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Coordinate) => byteLaw)

end
end FormalProof4FHE.HasteBoots.WhirDynamicDomains
