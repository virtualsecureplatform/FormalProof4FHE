module
public import FormalProof4FHE.HasteBoots.HayateRustTagOrigins
public import FormalProof4FHE.HasteBoots.HayateRustTagReads
public import FormalProof4FHE.HasteBoots.HayateRustLeave

@[expose] public section
/-!
# Entry tag independence along projected Rust control flow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTagSafety

open HayateRustMir HayateRustRegisterView HayateRustTagOrigins
open HayateRustTagReads
open HayateRustSource (methods tags)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {o : Origin} {ds : List Nat} {shape : Views} {i pc d y n : Nat}
    {op : Instruction} {v : Option Nat} {bb : Block}
    {t : Terminator} {post : Option SiteRef} {table : List (Nat × Nat)}
/-- None of the listed raw tags still depends on an entry register. -/
def Ready (o : Origin) (ds : List Nat) : Prop := ∀ d ∈ ds, o d = none

theorem start (top : i < 183) : Ready o (entry i 1) := by
  have h := (Bool.and_eq_true_iff.mp (checked top)).1
  simp only [List.isEmpty_iff] at h
  simp [Ready,h]

theorem block (top : i < 183) (mem : bb ∈ (methods i).blocks)
    (h : Ready o (entry i (bb.number+1))) : Ready o (required i bb) := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checked top)).2 bb mem
  exact fun d hd => h d (List.contains_iff_mem.mp (List.all_eq_true.mp ok d hd))

theorem observed :
    Ready o (observe shape d ds) ↔ read shape o d = none ∧ Ready o ds := by
  by_cases sep : shape d = .separate <;> simp [Ready,observe,HayateRustTagOrigins.read,sep]

theorem written : Ready (write o d v) ds ↔ (d ∈ ds → v = none) ∧ Ready o (kill d ds) := by
  constructor
  · intro h
    constructor
    · intro mem
      simpa [write] using h d mem
    · intro j hj
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hj
      simpa [write,bne_iff_ne.mp ne] using h j mem
  · rintro ⟨same,other⟩ j hj
    by_cases he : j = d
    · subst j
      simp [write,same hj]
    · simp only [write,ite_eq_right he]
      exact other j (List.mem_filter.mpr ⟨hj,bne_iff_ne.mpr he⟩)

theorem step (h : Ready o (before shape op ds)) : Ready (update shape o op) ds := by
  cases op with
  | visit => exact h
  | unwrap => exact (observed.mp h).2
  | invoke => exact written.mpr ⟨fun _ => rfl,h⟩
  | put d rhs =>
    apply written.mpr
    cases rhs with
    | any | tag => exact ⟨fun _ => rfl,h⟩
    | read src =>
      rw [before] at h
      split at h
      · exact ⟨fun _ => (observed.mp h).1,(observed.mp h).2⟩
      · rename_i missing
        exact ⟨fun mem => (missing (List.contains_iff_mem.mpr mem)).elim,h⟩
theorem returned (h : Ready o (HayateRustTagReads.exit i (.ret post)))
    (check : (methods i).checked = true) : read (tags i) o 0 = none := by
  simp only [HayateRustTagReads.exit,check,ite_true] at h
  exact (observed.mp h).1

theorem condition (h : Ready o (HayateRustTagReads.exit i (.bool d y n post))) :
    read (tags i) o d = none := (observed.mp h).1

theorem choice (h : Ready o (HayateRustTagReads.exit i (.switchInt d table n))) :
    read (tags i) o d = none := (observed.mp h).1

theorem successor (h : Ready o (HayateRustTagReads.exit i t)) (mem : pc ∈ successors t) :
    Ready o (entry i pc) := by
  have safe : Ready o ((successors t).flatMap (entry i)) := by
    cases t with
    | bool | switchInt => exact (observed.mp h).2
    | ret =>
      simp only [HayateRustTagReads.exit] at h
      split at h
      · exact (observed.mp h).2
      · exact h
    | _ => exact h
  exact fun x hx => safe x (List.mem_flatMap.mpr ⟨pc,mem,hx⟩)

theorem selected (value : Nat) :
    (HayateRustLeave.select value table).getD n + 1 ∈ successors (.switchInt d table n) := by
  have h := HayateRustLeave.selected value table
  cases e : HayateRustLeave.select value table with
  | none => exact List.mem_cons_self
  | some j =>
    rw [e] at h
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(value,j),h,rfl⟩)
end
end FormalProof4FHE.HasteBoots.HayateRustTagSafety
