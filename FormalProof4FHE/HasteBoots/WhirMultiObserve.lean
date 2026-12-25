module
public import FormalProof4FHE.HasteBoots.WhirHonestTree

@[expose] public section
/-! Measurable branches even when the selected object has no measurable space. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiObserve
open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestTree (digest layer root rise top)
open WhirHonestSiblings (Layer children)
open scoped Classical
noncomputable section

variable {Ω A B : Type} [MeasurableSpace Ω]

def Seen (f : Ω → A) := ∀ a, MeasurableSet {w | f w = a}

theorem branch {f : Ω → A} [Countable A] (h : Seen f) (P : A → Ω → Prop)
    (g : ∀ a, MeasurableSet {w | P a w}) :
    MeasurableSet {w | P (f w) w} := by
  have eq : {w | P (f w) w} = ⋃ a, {w | f w = a} ∩ {w | P a w} := by
    ext
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun a => (h a).inter (g a)

theorem constant (a : A) : Seen (fun _ : Ω => a) := by
  intro b
  by_cases h : a = b <;> simp [h]

theorem bind {f : Ω → A} [Countable A] (h : Seen f) {g : A → Ω → B}
    (hg : ∀ a, Seen (g a)) : Seen (fun w => g (f w) w) :=
  fun b => branch h (fun a w => g a w = b) fun a => hg a b

theorem map {f : Ω → A} [Countable A] (h : Seen f) (g : A → B) :
    Seen (fun w => g (f w)) :=
  bind h (g := fun a _ => g a) (fun _ => constant _)

theorem pair {f : Ω → A} {g : Ω → B} (hf : Seen f) (hg : Seen g) :
    Seen (fun w => (f w,g w)) := by
  rintro ⟨a,b⟩
  simpa only [Prod.mk.injEq,Set.ofPred_and] using (hf a).inter (hg b)

theorem array {I : Type} [Countable I] {f : Ω → I → A} (h : ∀ i, Seen (fun w => f w i)) :
    Seen f := by
  intro a
  simp only [funext_iff,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => h i (a i)

theorem read (x : Input) (i n : ℕ) : Seen (fun w => block w x i n) :=
  fun a => block_measurable x i n (measurableSet_singleton a)

theorem hash {f : World → Input} (h : Seen f) : Seen (fun w => digest w (f w)) :=
  bind h (g := fun a w => digest w a) fun a => read a 0 64

theorem climb (h l : ℕ) (f : World → Layer) (ok : ∀ i, Seen (fun w => f w i)) :
    Seen (fun w => top w h l (f w)) := by
  induction h generalizing l f with
  | zero => exact ok 0
  | succ h ih =>
    apply ih (l+1) (fun w => rise w (l+1) (f w))
    intro i
    apply hash
    exact map (pair (ok (2*i)) (ok (2*i+1))) (WhirMultiProof.node (l+1) i)

theorem tree {P : Type} (encode : ℕ → P → Input) (data : ℕ → P) (h : ℕ) :
    Seen (fun w => root w encode data h) :=
  climb h 0 (fun w => layer w encode data) (fun i => read (encode i (data i)) 0 64)

end
end FormalProof4FHE.HasteBoots.WhirMultiObserve
