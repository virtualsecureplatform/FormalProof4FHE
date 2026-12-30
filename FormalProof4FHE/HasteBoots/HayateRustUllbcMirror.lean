module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEscape

@[expose] public section
/-!
# Private frame entry preserves all caller addresses and slice metadata
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMirror

open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcFrame (Image)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (store replace rebuild)
open HayateRustUllbcRelocate
open HayateRustUllbcEscape (exportValue export_iff)
open HayateRustUllbcHeap (textBytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
/-- Only the caller's portion of the callee heap is compared. -/
def Mirror (before after : Heap) :=
  ∀ r, after (push r) = value push (before r)

def image (mem : Heap) (values : List Datum) : Image where
  argument k := value push (values[k]?.getD .vacant)
  global g := value push (mem (.global g))
  allocated d := value push (mem (pop (.allocation d)))

def enter (i : Nat) (mem : Heap) (values : List Datum) : Heap :=
  loadFrame (sourceBody i).arity (image mem values)

theorem mirror (i : Nat) (mem : Heap) (values : List Datum) :
    Mirror mem (enter i mem values) := by
  intro r
  have eq : enter i mem values (push r) = value push (mem (pop (push r))) := by
    cases r <;> rfl
  rw [eq,pop_push]

theorem argument (arity : values.length = (sourceBody i).arity) (pos : values[k]? = some v) :
    enter i mem values (.localSlot (k+1)) = value push v := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp pos
  rw [arity] at h
  simp only [enter,loadFrame,ite_eq_left h,image,pos,Option.getD_some]

theorem present (v : Datum) : (value push v).present = v.present.map (value push) := by
  cases v <;> rfl

theorem metadata (v : Datum) : (value push v).metadata = v.metadata := by
  cases v with
  | pointer a len => cases len <;> rfl
  | _ => rfl

theorem target (v : Datum) : (value push v).target = v.target.map (address push) := by
  cases v with
  | pointer a len => cases len <;> rfl
  | _ => rfl

theorem fields (v : Datum) (form : Field) :
    (value push v).fields form = (v.fields form).map (List.map (value push)) := by
  cases form <;> cases v <;> try rfl
  all_goals simp only [value,map_eq,Datum.fields,List.length_map]; split <;> rfl

theorem elements (v : Datum) :
    (value push v).elements = v.elements.map (List.map (value push)) := by
  cases v <;> try rfl
  all_goals simp only [value,map_eq,Datum.elements,Option.map_some]

theorem static_text (s : String) : (textBytes s).map (value push) = textBytes s := by
  simp only [textBytes,List.map_map]
  rfl

/-- Evaluating a relocated address gives exactly the relocated
    original value, including failure on vacant or invalid places. -/
theorem Mirror.load (h : Mirror before after) (a : Address) :
    (address push a).load after = (a.load before).map (value push) := by
  induction a with
  | root r => rw [address,Address.load,h r,present,Address.load]
  | staticText s => simp only [address,Address.load,Option.map_some,value,map_eq,static_text]
  | field a form k ih =>
    rw [address,Address.load,Address.load,ih]
    cases a.load before with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,fields]
      cases v.fields form with
      | none => rfl
      | some xs =>
        simp only [Option.map_some,Option.bind_some,List.getElem?_map]
        cases xs[k]? with
        | none => rfl
        | some x => exact present x
  | element a k ih =>
    rw [address,Address.load,Address.load,ih]
    cases a.load before with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,elements]
      cases v.elements with
      | none => rfl
      | some xs =>
        simp only [Option.map_some,Option.bind_some,List.getElem?_map]
        cases xs[k]? with
        | none => rfl
        | some x => exact present x
  | metadata a ih =>
    rw [address,Address.load,Address.load,ih]
    cases a.load before with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,metadata]
      cases x.metadata <;> rfl
  | slice a n ih =>
    rw [address,Address.load,Address.load,ih]
    cases a.load before with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,elements]
      cases v.elements with
      | none => rfl
      | some xs =>
        simp only [Option.map_some,Option.bind_some,List.length_map,← List.map_take]
        split
        · simp only [Option.map_some,value,map_eq]
        · rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMirror
