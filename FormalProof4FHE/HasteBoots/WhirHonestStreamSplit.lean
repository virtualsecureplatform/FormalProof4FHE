module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEncoding
import all FormalProof4FHE.HasteBoots.WhirHonestStreamExposure

@[expose] public section
/-! Independence of preparation and audit traces under the two fixed encodings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplit
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace seen record partition chosen)
open WhirAuxFinish (cell)
open WhirPreludeCases (tape logs)
open WhirHonestStreamEncoding (prep escape domain prepInjective escapeInjective apart)
open WhirHonestStreamExposure (part)
open WhirLifetimeSearch (path member on_path)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open scoped Classical
noncomputable section

def lift (f : Input → Input) : Coordinate → Coordinate
  | .inl (x,i) => .inl (f x,i)
  | .inr (x,i) => .inr (f x,i)

private theorem inj {f : Input → Input} (ok : Function.Injective f) : Function.Injective (lift f) := by
  rintro (⟨a,i⟩|⟨a,i⟩) (⟨b,j⟩|⟨b,j⟩) <;> simp [lift,ok.eq_iff]

private theorem distinct (c d : Coordinate) : lift prep c ≠ lift escape d := by
  rcases c with ⟨x,i⟩|⟨x,i⟩ <;> rcases d with ⟨y,j⟩|⟨y,j⟩ <;> simp [lift,apart]

def branch (f : Input → Input) (l : Trace) := domain f ⁻¹' cell l

private theorem representation {f : Input → Input} (ok : Function.Injective f) (l : Trace) :
    branch f l = assignment ((seen l).image (lift f)) (tape l ∘ Function.invFun (lift f)) := by
  ext w
  have eq (c : Coordinate) : domain f w c = w (lift f c) := by
    rcases c with ⟨_,_⟩|⟨_,_⟩ <;> rfl
  constructor
  · intro h c hc
    obtain ⟨d,m,rfl⟩ := Finset.mem_image.mp hc
    rw [← eq,Function.comp_apply,Function.leftInverse_invFun (inj ok)]
    exact h d m
  · intro h c hc
    have e := h _ (Finset.mem_image_of_mem (lift f) hc)
    rw [Function.comp_apply,Function.leftInverse_invFun (inj ok)] at e
    exact (eq c).trans e

theorem independent (l t : Trace) :
    law (branch prep l ∩ branch escape t) = law (cell l) * law (cell t) := by
  let A := (seen l).image (lift prep)
  let B := (seen t).image (lift escape)
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c m h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
    exact distinct d e eq.symm
  let u := tape l ∘ Function.invFun (lift prep)
  let v := tape t ∘ Function.invFun (lift escape)
  have eq : branch prep l ∩ branch escape t =
      assignment (A ∪ B) (fun c => if c ∈ A then u c else v c) := by
    rw [representation prepInjective,representation escapeInjective]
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
  rw [eq,assignment_mass,Finset.card_union_of_disjoint sep,pow_add]
  unfold A B
  rw [Finset.card_image_of_injective _ (inj prepInjective),
    Finset.card_image_of_injective _ (inj escapeInjective),cell,cell,assignment_mass,assignment_mass]
  rfl

private theorem localBound {Y : Type} (q : Program Y) (e : Set World)
    (stable : ∀ w v, path q w = path q v → (w ∈ e ↔ v ∈ e)) (l : Trace) :
    law (branch prep l ∩ domain escape ⁻¹' e) ≤ law (cell l) * law e := by
  let cover := fun t => if cell t ⊆ e then branch prep l ∩ branch escape t else ∅
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (logs (record q)) cover).trans ?_)
  · rintro w ⟨hw,hit⟩
    let v := domain escape w
    have mem := member q v
    have sub : cell (path q v) ⊆ e := fun z hz =>
      (stable v z ((on_path _ _ mem z).mp hz).symm).mp hit
    refine Set.mem_iUnion₂.mpr ⟨_,mem,?_⟩
    rw [show cover (path q v) = _ from ite_eq_left sub]
    exact ⟨hw,(on_path _ _ mem v).mpr rfl⟩
  · rw [part q e,Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold cover
    split
    · rename_i sub
      rw [Set.inter_eq_self_of_subset_left sub,independent]
    · rw [measure_empty]
      exact zero_le

variable {X Y : Type} (p : Program X) (q : X → Program Y) (e : X → Set World)

theorem adaptive (stable : ∀ x w v, path (q x) w = path (q x) v → (w ∈ e x ↔ v ∈ e x))
    (ε : ENNReal) (bound : ∀ x, law (e x) ≤ ε) :
    law {w | domain escape w ∈ e (value p (domain prep w))} ≤ ε := by
  let cover := fun l => branch prep l ∩ domain escape ⁻¹' e (chosen p l)
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (logs (record p)) cover).trans ?_)
  · intro w h
    let u := domain prep w
    refine Set.mem_iUnion₂.mpr ⟨_,member p u,(on_path p _ (member p u) u).mpr rfl,?_⟩
    rw [WhirLifetimeSearch.value]
    exact h
  · refine (Finset.sum_le_sum (fun l _ => (localBound _ _ (stable (chosen p l)) l).trans
      (mul_le_mul_of_nonneg_left (bound _) zero_le))).trans ?_
    rw [← Finset.sum_mul,← partition,measure_univ,one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplit
