module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaRisk

@[expose] public section
/-! Bound the joint charge by distinct payloads from accepting requests. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaCount
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open WhirHonestStreamSchemaRisk
open WhirHonestStreamSchemaKeys
open WhirHonestStreamEntries (Entry)
open WhirHonestStreamAlternatives (memberRequest requests)
open WhirHonestStreamRouting (program)
open WhirHonestStreamEntryWidth (headersOn depthOn chargeOn)
open scoped Classical

variable {X : Type} (p : Program X) (route : X → Request)

def bucket (k : Key) := (live p route).filter fun b => key b = k

variable (c : Anchor)

def choices := (bucket p route (key c.b)).image (payload c)

private theorem selected (w : World) (h : keep route c (value p w))
    (ok : value (program p (normalized route c)) w ≠ none) :
    payload c (route (value p w)) ∈ choices p route c := by
  have accepted : value (program p route) w ≠ none := (replay p route c w h).trans_ne ok
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨memberRequest p route w,w,rfl,accepted⟩,h.2⟩,rfl⟩

def fiber (d : Digest) (e : Entry c.s) :=
  (choices p route c).filter fun v => v.1 d = e

theorem depth (d : Digest) (e : Entry c.s) :
    depthOn p c.s c.b.advice c.b.layout c.b.install
      (fun x => (payload c (route x)).1) (fun x => (payload c (route x)).2)
      (keep route c) d e ≤ (fiber p route c d e).card := by
  apply Finset.sup_le
  intro rs _
  split
  · rename_i eq
    let f := fun v : Payload c.s => v.2 rs
    refine (Finset.card_le_card (t := (fiber p route c d e).image f) ?_).trans
      Finset.card_image_le
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,w,hw,h,_,he,ok⟩ := Finset.mem_filter.mp ht
    have heq : (payload c (route (value p w))).1 d = e :=
      (congrArg (payload c (route (value p w))).1 eq.symm).trans he
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨selected p route c w h ok,heq⟩,
      congrArg (fun z => (payload c (route z)).2 rs) hw.symm⟩
  · exact Nat.zero_le _

private theorem upper {A : Type} [Fintype A] (f : A → ℕ) (m : ℕ)
    (h : ∀ a, f a ≤ m) : Finset.univ.sup f ≤ m :=
  Finset.sup_le fun a _ => h a

theorem capped : width p route c ≤ (choices p route c).card := by
  unfold width WhirHonestStreamEntryWidth.widthOn
  refine upper _ _ fun d => ?_
  rw [chargeOn]
  refine (Finset.sum_le_sum fun e _ => depth p route c d e).trans ?_
  unfold fiber
  exact (Finset.sum_card_fiberwise_eq_card_filter _ _ (fun v : Payload c.s => v.1 d)).le.trans
    (Finset.card_le_card (Finset.filter_subset _ _))

theorem total : count p route ≤ (live p route).card := by
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun j : ↥(keys p route) =>
    width p route (anchor p route j)) (g := fun j => (bucket p route j.val).card) ?_).trans_eq ?_
  · intro j _
    refine (capped p route (anchor p route j)).trans (Finset.card_image_le.trans_eq ?_)
    rw [grouped]
  · change (∑ j ∈ (keys p route).attach, (bucket p route j.val).card) = _
    rw [Finset.sum_attach (keys p route) (fun j => (bucket p route j).card)]
    unfold bucket
    exact (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
      unfold keys
      rw [Finset.filter_eq_self.mpr (fun b hb => Finset.mem_image_of_mem key hb)])

theorem reachable : count p route ≤ (requests p route).card :=
  (total p route).trans (Finset.card_le_card (Finset.filter_subset _ _))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSchemaCount
