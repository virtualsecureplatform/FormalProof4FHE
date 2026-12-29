module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseEffects
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcBorrow

@[expose] public section
/-!
# Write back the returned value and only the statically selected mutable references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWriteback

open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcFrame (Image)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (store replace rebuild)
open HayateRustUllbcRelocate
open HayateRustUllbcEscape (exportValue export_iff)
open HayateRustUllbcHeap (textBytes)
open HayateRustUllbcMirror (Mirror fields elements)
open HayateRustUllbcMirror (present target)
open HayateRustUllbcEffects (Path Change follow effects destination)
open HayateRustUllbcRebaseStore (overlay mirrors write)
open HayateRustSource (mutablePaths count)
open HayateRustUllbcCall (Reply)
open HayateRustUllbcEffects (apply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
variable {p : Path} {change : Change} {changes : List Change} {inner : Heap}
variable {ps : List Path} {ans : Reply} {final : Heap}
def paths (i : Nat) := mutablePaths (sourceBody i).decl

def source : Path → Nat
  | .arg k => k
  | .field p .. | .element p .. | .deref p => source p

def census :=
  let all := (List.range count).map paths
  (all.countP (fun xs => !xs.isEmpty),all.flatten.length,
    all.flatten.countP (fun p => match p with | .arg _ => false | _ => true))

set_option maxHeartbeats 38000000 in
theorem verified :
    (List.range count).all (fun i =>
      decide ((paths i).length ≤ 2) && (paths i).all fun p =>
        decide (source p < (sourceBody i).arity)) = true ∧
      census = (102,126,22) := by decide +kernel

theorem footprint (top : i < count) :
    (paths i).length ≤ 2 ∧ ∀ p ∈ paths i, source p < (sourceBody i).arity := by
  have h := List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h

/-- Choose the target in the caller's original memory. Read the
    associated value at that same address in the final child frame. -/
def update (mem : Heap) (values : List Datum) (post : Heap) (p : Path) : Option Change := do
  let a ← (follow mem values p).bind Datum.target
  let x ← (address push a).load post
  return .update p (← exportValue x)

def reply (i : Nat) (mem : Heap) (values : List Datum) (post : Heap) : Option Reply := do
  let v ← exportValue (← (post (.localSlot 0)).present)
  let writes ← (paths i).mapM (update mem values post)
  return ⟨v,writes⟩

def Written (mem : Heap) (values : List Datum) (post : Heap) (p : Path) (c : Change) : Prop :=
  ∃ a v, (follow mem values p).bind Datum.target = some a ∧
    (address push a).load post = some (value push v) ∧ c = .update p v

theorem update_iff :
    update mem values final p = some change ↔ Written mem values final p change := by
  constructor
  · intro ok
    rw [update] at ok
    obtain ⟨a,ref,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,good,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨a,v,ref,read.trans (congrArg some (export_iff.mp good)),rfl⟩
  · rintro ⟨a,v,ref,read,rfl⟩
    simp only [update,Option.bind_eq_bind,ref,Option.bind_some,read,HayateRustUllbcEscape.imported]
    rfl

inductive Updates (mem : Heap) (values : List Datum) (post : Heap) :
    List Path → List Change → Prop
  | nil : Updates mem values post [] []
  | cons {p : Path} {c : Change} {ps : List Path} {cs : List Change}
      (head : Written mem values post p c) (tail : Updates mem values post ps cs) :
      Updates mem values post (p :: ps) (c :: cs)

theorem updates_iff :
    ps.mapM (update mem values final) = some changes ↔
      Updates mem values final ps changes := by
  induction ps generalizing changes with
  | nil =>
    constructor
    · intro eq; cases eq; exact .nil
    · intro h; cases h; rfl
  | cons p ps ih =>
    rw [List.mapM_cons]
    constructor
    · intro ok
      obtain ⟨c,h,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨cs,later,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact .cons (update_iff.mp h) (ih.mp later)
    · intro h
      cases h with
      | cons first tail =>
        rw [update_iff.mpr first,ih.mpr tail]
        rfl

theorem reply_iff :
    reply i mem values final = some ans ↔
      (final (.localSlot 0)).present = some (value push ans.value) ∧
      Updates mem values final (paths i) ans.changes := by
  constructor
  · intro ok
    rw [reply] at ok
    obtain ⟨v,ret,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,good,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs,wrote,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨ret.trans (congrArg some (export_iff.mp good)),updates_iff.mp wrote⟩
  · rintro ⟨ret,wrote⟩
    rw [reply,ret,updates_iff.mpr wrote]
    simp only [Option.bind_eq_bind,Option.bind_some,HayateRustUllbcEscape.imported]
    rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWriteback
