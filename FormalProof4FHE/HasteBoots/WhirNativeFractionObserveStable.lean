module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionActivationPublic

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStable
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

/-- A world-dependent value is fixed near each world. The topology is
the product of discrete byte spaces, with no topology assumed on A. -/
def Stable (f : World → A) := ∀ w : World, ∀ᶠ v in 𝓝 w, f v = f w

theorem Stable.seen {f : World → A} (hf : Stable f) : Seen f := by
  intro a
  apply IsOpen.measurableSet
  apply isOpen_iff_mem_nhds.mpr
  intro w eq
  exact (hf w).mono (fun _ p => p.trans eq)

theorem constant (a : A) : Stable (fun _ => a) := fun _ => Eventually.of_forall fun _ => rfl

theorem Stable.bind {f : World → A} (hf : Stable f) {g : A → World → B}
    (hg : ∀ a, Stable (g a)) : Stable (fun w => g (f w) w) := by
  intro w
  filter_upwards [hf w,hg (f w) w] with v eq h
  exact (congrArg (fun a => g a v) eq).trans h

theorem Stable.map {f : World → A} (hf : Stable f) (g : A → B) :
    Stable (fun w => g (f w)) :=
  hf.bind (g := fun a _ => g a) fun _ => constant _

theorem Stable.both {f : World → A} {g : World → B}
    (hf : Stable f) (hg : Stable g) : Stable (fun w => (f w,g w)) := by
  intro w
  filter_upwards [hf w,hg w] with _ h k using Prod.ext h k

theorem vector {I : Type} [Finite I] {f : World → I → A}
    (h : ∀ i, Stable (fun w => f w i)) : Stable f := by
  intro w
  exact (eventually_all.mpr (fun i => h i w)).mono (fun _ eq => funext eq)

theorem single (i : Coordinate) : Stable (fun w => w i) := by
  intro w
  have h : ContinuousAt (fun x : World => x i) w := (continuous_apply i).continuousAt
  exact h.preimage_mem_nhds (t := {w i}) ((isOpen_discrete _).mem_nhds rfl)

theorem stream (x : Input) (off len : ℕ) : Stable (fun w => block w x off len) :=
  vector fun i => single (.inl (x,off+i.val))

theorem octets (x : Input) (off len : ℕ) : Stable (fun w => bytes w x off len) :=
  (stream x off len).map List.ofFn

theorem program (p : Program A) : Stable (value p) := by
  induction p with
  | pure => exact constant _
  | start _ _ ih => exact ih
  | read x off len next ih =>
    exact (octets x off len).bind (g := fun a => value (next a)) ih
  | hash x next ih =>
    exact (stream x 0 64).bind (g := fun a => value (next a)) ih

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStable
