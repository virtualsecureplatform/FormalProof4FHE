module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamReach

@[expose] public section
/-! Conditioning on a tagged preparation log leaves untouched audit logs at their original mass. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamTag
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace seen)
open WhirAuxFinish (cell)
open WhirPreludeCases (tape)
open WhirHonestStreamDomain (name domain)
open WhirHonestStreamCache (keys key)
open ObservationReplay (coordinates footprint)
open WhirSharedMachine (view)
open scoped Classical
noncomputable section

abbrev Tag (n : ℕ) := Fin n → Byte

def readTag (n : ℕ) (x : Input) : Tag n := fun i => x[i.val]?.getD 0

def touched (n : ℕ) (t : Trace) := (keys t).image (readTag n)

variable {n : ℕ} (s : Tag n)

def lift : Coordinate → Coordinate
  | .inl (x,i) => .inl (List.ofFn s ++ x,i)
  | .inr (x,i) => .inr (List.ofFn s ++ x,i)

theorem injective : Function.Injective (lift s) := by
  rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,j⟩|⟨b,j⟩) <;> simp [lift]

private theorem tag (x : Input) : readTag n (List.ofFn s ++ x) = s := by
  funext i
  unfold readTag
  rw [List.getElem?_append_left (by simp)]
  simp [i.isLt]

private theorem observed (t : Trace) (c : Coordinate) (m : c ∈ seen t) : name c ∈ keys t := by
  obtain ⟨o,ho,h⟩ := Finset.mem_biUnion.mp m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨u,hu,?_⟩
  cases u with
  | start => cases (Finset.notMem_empty _ h)
  | output | hash =>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rfl

variable (l t : Trace)

def branch := domain (List.ofFn s) ⁻¹' cell l

private theorem representation :
    branch s l = assignment ((seen l).image (lift s)) (tape l ∘ Function.invFun (lift s)) := by
  ext w
  have eq (c : Coordinate) : domain (List.ofFn s) w c = w (lift s c) := by
    rcases c with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  constructor
  · intro h c hc
    obtain ⟨d,m,rfl⟩ := Finset.mem_image.mp hc
    rw [← eq,Function.comp_apply,Function.leftInverse_invFun (injective s)]
    exact h d m
  · intro h c hc
    have e := h _ (Finset.mem_image_of_mem (lift s) hc)
    rw [Function.comp_apply,Function.leftInverse_invFun (injective s)] at e
    exact (eq c).trans e

theorem mass : law (branch s l) = law (cell l) := by
  rw [representation,cell,assignment_mass,assignment_mass,
    Finset.card_image_of_injective _ (injective s)]
  rfl

theorem independent (h : s ∉ touched n t) :
    law (cell t ∩ branch s l) = law (cell t) * law (cell l) := by
  have sep : Disjoint (seen t) ((seen l).image (lift s)) := by
    apply Finset.disjoint_left.mpr
    intro c m mem
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp mem
    apply h
    refine Finset.mem_image.mpr ⟨_,observed t _ m,?_⟩
    rcases d with ⟨x,i⟩|⟨x,i⟩ <;> exact tag s x
  let A := seen t
  let B := (seen l).image (lift s)
  let v := tape l ∘ Function.invFun (lift s)
  have e : cell t ∩ branch s l =
      assignment (A ∪ B) (fun c => if c ∈ A then tape t c else v c) := by
    rw [representation]
    ext w
    constructor
    · rintro ⟨left,right⟩ c hc
      dsimp only
      split
      · exact left _ (by assumption)
      · exact right _ ((Finset.mem_union.mp hc).resolve_left (by assumption))
    · intro hw
      constructor
      · intro c hc
        exact (hw c (Finset.mem_union_left _ hc)).trans (ite_eq_left hc)
      · intro c hc
        exact (hw c (Finset.mem_union_right _ hc)).trans
          (ite_eq_right (fun m => Finset.disjoint_left.mp sep m hc))
  rw [e,assignment_mass,Finset.card_union_of_disjoint sep,pow_add]
  rw [Finset.card_image_of_injective _ (injective s),cell,cell,assignment_mass,assignment_mass]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamTag
