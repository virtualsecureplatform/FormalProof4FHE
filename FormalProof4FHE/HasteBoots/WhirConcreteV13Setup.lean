module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13Profile
public import FormalProof4FHE.HasteBoots.WhirMultiRegistration
public import FormalProof4FHE.HasteBoots.WhirMultiDomains

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Setup

open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirMultiObserve (Seen branch)
open WhirConcreteV13Key (Coins generate)
open WhirConcreteV13Profile (template lift plain)
open WhirMultiRegistration (register)
open WhirHonestNativePublic (Trusted)
noncomputable section

abbrev Roots := (Fin 16 → Digest) × (Fin 13 → Digest)
variable (a : Coins)

def keyRoots (w : World) : Roots :=
  (WhirHonestNativeRegistry.keyRoots (template (generate a)) w lift,
    WhirHonestNativeKeys.switching (template (generate a)) w plain)

def trusted (p : Roots) : Trusted :=
  {template (generate a) with br := p.1, ks := p.2}

def setup (w : World) := trusted a (keyRoots a w)

theorem installed (w : World) :
    let t := setup a w
    t.key = generate a ∧ t.br = WhirHonestNativeRegistry.keyRoots t w lift ∧
      t.ks = WhirHonestNativeKeys.switching t w plain :=
  WhirHonestNativeKeys.installed (template (generate a)) w lift plain

theorem visible : Seen (keyRoots a) :=
  WhirMultiObserve.map (WhirMultiRegistration.visible (template (generate a))
    ⟨0,0⟩ ⟨0,0⟩ lift plain) fun p => (p.1,p.2.1)

/- Prefix 0 is reserved for the key tables. Prefix 1 holds the entire
salted session, so the public parameters may select the adaptive strategy. -/
variable {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

def split (x : S × World) := ((WhirMultiDomains.tapes x.2).1,(x.1,(WhirMultiDomains.tapes x.2).2))

theorem independent : MeasurePreserving (split (S := S)) (μ.prod law) (law.prod (μ.prod law)) := by
  have first : MeasurePreserving (Prod.map (@id S) WhirMultiDomains.tapes)
      (μ.prod law) (μ.prod (law.prod law)) := by
    refine ⟨measurable_id.prodMap WhirMultiDomains.shared.measurable,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id WhirMultiDomains.shared.measurable,
      Measure.map_id,WhirMultiDomains.shared.map_eq]
  have second := (measurePreserving_prodAssoc μ law law).symm.comp first
  have swap : MeasurePreserving (Prod.map (@Prod.swap S World) (@id World))
      ((μ.prod law).prod law) ((law.prod μ).prod law) := by
    refine ⟨measurable_swap.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.map_id,Measure.prod_swap]
  exact (measurePreserving_prodAssoc law μ law).comp (swap.comp second)

theorem integrate (E : Trusted → Set (S × World)) (b : ENNReal)
    (le : ∀ p, (μ.prod law) (E (trusted a p)) ≤ b) :
    (μ.prod law) {x | (split x).2 ∈ E (setup a (split x).1)} ≤ b := by
  let F := {z : World × S × World | z.2 ∈ toMeasurable (μ.prod law) (E (setup a z.1))}
  have m : MeasurableSet F :=
    branch (f := fun z : World × S × World => keyRoots a z.1)
      (fun p => measurable_fst (visible a p))
      (fun p z => z.2 ∈ toMeasurable (μ.prod law) (E (trusted a p)))
      (fun _ => measurable_snd (measurableSet_toMeasurable _ _))
  refine (measure_mono ?_).trans (((independent μ).measure_preimage_le F).trans ?_)
  · exact fun x h => subset_toMeasurable (μ.prod law) (E (setup a (split x).1)) h
  rw [Measure.prod_apply m]
  refine (lintegral_mono (g := fun _ => b) ?_).trans (by simp)
  intro u
  change (μ.prod law) (toMeasurable (μ.prod law) (E (setup a u))) ≤ b
  rw [measure_toMeasurable]
  exact le _

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Setup
