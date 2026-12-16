module
public import FormalProof4FHE.HasteBoots.WhirHonestViewScan

@[expose] public section
/-! Equivalent selections have identical view bounds, including digest and stream aliases. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestViewOverlap
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirGroundQueries (answer)
open WhirHonestViewOptions (options possible essential keys chunk sufficient enough)
open WhirSharedMachine (shared)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X)

theorem changes (x : Input) : x ∈ essential p ↔
    ∃ w v, options p w ≠ options p v ∧ ∀ y, y ≠ x → ∀ i : ℕ, w (.inl (y,i)) = v (.inl (y,i)) := by
  constructor
  · intro hx
    obtain ⟨_,w,v,ne,eq⟩ := Finset.mem_filter.mp hx
    let z : World := fun c => if c.elim Prod.fst Prod.fst = x then v c else w c
    have other (y : Input) (h : y ≠ x) (i : ℕ) : w (.inl (y,i)) = z (.inl (y,i)) := by
      simp [z,h]
    refine ⟨w,z,?_,other⟩
    intro same
    apply ne
    refine same.trans (sufficient p z v ?_)
    intro y hy
    by_cases h : y = x
    · subst y
      unfold chunk bytes
      apply congrArg List.ofFn
      funext i
      simp [block,shake,z]
    · rw [← eq y hy h]
      unfold chunk bytes
      apply congrArg List.ofFn
      funext i
      exact (other y h _).symm
  · rintro ⟨w,v,ne,eq⟩
    by_contra miss
    apply ne
    apply enough p w v
    intro y hy
    have h : y ≠ x := by rintro rfl; exact miss hy
    unfold chunk bytes
    apply congrArg List.ofFn
    funext i
    exact eq y h _

theorem equivalent (q : Program X) (h : ∀ w, answer p w = answer q w) :
    options p = options q ∧ essential p = essential q := by
  have eq : options p = options q := by
    funext w
    ext a
    simp only [possible,h]
  refine ⟨eq,?_⟩
  ext x
  rw [changes,changes,eq]

def slice (d : Digest) (off n : ℕ) (h : off + n ≤ 64) :=
  List.ofFn (fun i : Fin n => d ⟨off + i.val,by omega⟩)

variable (x : Input) (off n : ℕ) (h : off + n ≤ 64) (k : Digest → Input → Program X)

def twice : Program X := .hash x fun d => .read x off n (k d)

def once : Program X := .hash x fun d => k d (slice d off n h)

theorem aliasing (w : World) : answer (twice x off n k) w = answer (once x off n h k) w := by
  have eq : bytes (shared w) x off n = slice (sha512 (shared w) x) off n h := by
    unfold bytes slice
    apply congrArg List.ofFn
    funext i
    simp [block,shake,WhirSharedMachine.digest,shared]
  unfold answer twice once
  rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
  let d := sha512 (shared w) x
  change answer (.read x off n (k d)) w = answer (k d (slice d off n h)) w
  unfold answer
  rw [run,ObservationReplay.run_bind]
  change answer (k d (bytes (shared w) x off n)) w = _
  rw [eq]
  rfl

theorem noExtra :
    options (twice x off n k) = options (once x off n h k) ∧
      essential (twice x off n k) = essential (once x off n h k) :=
  equivalent _ _ (aliasing x off n h k)

end
end FormalProof4FHE.HasteBoots.WhirHonestViewOverlap
