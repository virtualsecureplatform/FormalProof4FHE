module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseStore

@[expose] public section
/-!
# Transport argument paths and external effects across private frame entry
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseEffects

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
variable {p : Path} {change : Change} {changes : List Change} {inner : Heap}
theorem access (items : Option (List Datum)) (k : Nat) :
    (do (← (items.map (List.map (value push))))[k]?.bind Datum.present) =
      (do (← items)[k]?.bind Datum.present).map (value push) := by
  cases items with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,List.getElem?_map]
    cases xs[k]? with
    | none => rfl
    | some x => exact present x

/-- Path traversal includes all dereferences in the *entry* heap,
    even after a previous effect has changed a pointer. -/
theorem path (h : Mirror before after) (values : List Datum) (p : Path) :
    follow after (values.map (value push)) p =
      (follow before values p).map (value push) := by
  induction p with
  | arg k =>
    rw [follow,follow,List.getElem?_map]
    cases values[k]? with
    | none => rfl
    | some x => exact present x
  | deref p ih =>
    rw [follow,follow,ih]
    cases follow before values p with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,target]
      cases x.target with
      | none => rfl
      | some addr => exact h.load addr
  | field p form k ih =>
    rw [follow,follow,ih]
    cases follow before values p with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,fields]
      exact access (x.fields form) k
  | element p k ih =>
    rw [follow,follow,ih]
    cases follow before values p with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,elements]
      exact access x.elements k

def lift : Change → Change
  | .allocate k v => .allocate (2*k+1) (value push v)
  | .update p v => .update p (value push v)

theorem dest (h : Mirror before after) (values : List Datum) (c : Change) :
    destination after (values.map (value push)) (lift c) =
      (destination before values c).map (address push) := by
  cases c with
  | allocate => rfl
  | update p v =>
    rw [lift,destination,destination,path h]
    cases follow before values p with
    | none => rfl
    | some x => exact target x

theorem applied (h : Mirror before after) (cur : Mirror mem inner)
    (values : List Datum) (c : Change) :
    HayateRustUllbcEffects.apply after (values.map (value push)) inner (lift c) =
      (HayateRustUllbcEffects.apply before values mem c).map (fun x => overlay x inner) := by
  rw [HayateRustUllbcEffects.apply,HayateRustUllbcEffects.apply,dest h]
  cases destination before values c with
  | none => rfl
  | some addr =>
    cases c with
    | update p v => exact write cur addr v
    | allocate k v =>
      have place : inner (.allocation (2*k+1)) = value push (mem (.allocation k)) :=
        cur (.allocation k)
      simp only [lift,Option.map_some,Option.bind_eq_bind,Option.bind_some,place]
      cases mem (.allocation k) <;> first | exact write cur addr v | rfl

theorem initial (cur : Mirror mem inner) : overlay mem inner = inner := by
  funext q
  by_cases h : outer q = true
  · rw [overlay,ite_eq_left h,← cur (pop q),push_pop h]
  · rw [overlay,ite_eq_right h]

theorem later (m n h : Heap) : overlay m (overlay n h) = overlay m h := by
  funext r
  simp only [overlay]
  split <;> rfl

theorem series (h : Mirror before after) (cur : Mirror mem inner)
    (values : List Datum) (cs : List Change) :
    (cs.map lift).foldlM (HayateRustUllbcEffects.apply after (values.map (value push))) inner =
      (cs.foldlM (HayateRustUllbcEffects.apply before values) mem).map
        (fun x => overlay x inner) := by
  induction cs generalizing mem inner with
  | nil => exact congrArg some (initial cur).symm
  | cons c cs ih =>
    rw [List.map_cons,List.foldlM_cons,List.foldlM_cons,applied h cur]
    cases HayateRustUllbcEffects.apply before values mem c with
    | none => rfl
    | some m =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,ih (mirrors m inner),later]

theorem changed (h : Mirror before after) (values : List Datum) (cs : List Change) :
    effects after (values.map (value push)) (cs.map lift) =
      (effects before values cs).map (fun x => overlay x after) :=
  series h h values cs
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseEffects
