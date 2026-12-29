module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateEvent
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGlobalTrace
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStatic

@[expose] public section
/-!
# Characterize private frame agreement by the actual machine-word parameters
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateImage

open HayateRustSource (sourceBody count)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustCalls (Call Value)
open HayateRustUllbcFrame (isWord fits layout inputSlots)
open HayateRustUllbcMirror (enter image)
open HayateRustUllbcRelocate (value push)
open HayateRustUllbcCall (Service Request prepare)
open HayateRustUllbc (Invocation)
open HayateRustUllbcGlobalTrace (Contains tick_preserves)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcPhases (Phase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i j k cb : Nat} {values : List Datum} {a : Call α}
    {mem after : Heap} {req : Request} {inv : Invocation} {lib : Service}
    {phases : List Phase} {g : Nat → Datum}
/-- The argument words in the typed call must be precisely the
    observed machine words at the positions in the Rust signature. -/
def Words (i : Nat) (a : Call α) (values : List Datum) :=
  ∀ k, k < (sourceBody i).arity → isWord (sourceBody i) k = true →
    ∃ n, n < 2^64 ∧ values[k]? = some (.bits n) ∧ a.arg k = .word n

theorem same (h : Words i a values) (mem : Heap) :
    HayateRustUllbcFrame.enter i a (image mem values) = some (enter i mem values) := by
  have fit : (inputSlots (sourceBody i)).all (fits a) = true := by
    apply List.all_eq_true.mpr
    intro d pos
    obtain ⟨k,p,rfl⟩ := List.mem_map.mp pos
    obtain ⟨r,w⟩ := List.mem_filter.mp p
    obtain ⟨n,lt,_,arg⟩ := h k (List.mem_range.mp r) w
    rw [fits,arg]
    exact decide_eq_true lt
  have eq : enter i mem values = layout (sourceBody i) a (image mem values) := by
    apply HayateRustUllbcRawImage.agree
    intro k lt word
    obtain ⟨n,_,got,arg⟩ := h k lt word
    simp only [image,got,arg]
    rfl
  simp only [HayateRustUllbcFrame.enter,fit,ite_true,eq]

theorem required (ok : HayateRustUllbcFrame.enter i a (image mem values) =
    some (enter i mem values)) : Words i a values := by
  obtain ⟨eq,all⟩ := HayateRustUllbcFrame.initialized ok
  intro k lt word
  have fits₀ := List.all_eq_true.mp all (k+1)
    (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr lt,word⟩,rfl⟩)
  have slot := congrFun eq (.localSlot (k+1))
  simp only [enter,HayateRustUllbcRawImage.loadFrame,layout,lt,word,ite_true,image] at slot
  rw [fits] at fits₀
  cases h : a.arg k <;> rw [h] at fits₀ <;> try contradiction
  rename_i n
  refine ⟨n,of_decide_eq_true fits₀,?_,rfl⟩
  rw [h] at slot
  cases e : values[k]? with
  | none => rw [e] at slot; contradiction
  | some x => rw [e] at slot; cases x <;> cases slot <;> rfl

theorem preserves (ran : phases.foldlM (tick lib) mem = some after) (ok : Contains g mem) :
    Contains g after := by
  induction phases generalizing mem with
  | nil => cases ran; exact ok
  | cons ph ps ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid,head,tail⟩ := Option.bind_eq_some_iff.mp ran
    exact ih tail (tick_preserves head ok)

theorem prepared (args : prepare mem inv = some (req,after)) (ok : Contains g mem) :
    Contains g after := by
  obtain ⟨_,_,_,resolved,moved⟩ := HayateRustUllbcCall.prepared args
  exact fun k => (HayateRustUllbcReadOnly.operands moved k).trans
    ((HayateRustUllbcImmutable.resolved resolved k).trans (ok k))

theorem constants (cb k : Nat) : value push (HayateRustUllbcStatic.image cb k) =
    HayateRustUllbcStatic.image cb k := by
  unfold HayateRustUllbcStatic.image
  split <;> rfl

theorem globals (ok : Contains (HayateRustUllbcStatic.image cb) mem) (values : List Datum) :
    (image mem values).global = HayateRustUllbcStatic.image cb := by
  funext k
  exact (congrArg (value push) (ok k)).trans (constants _ _)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateImage
