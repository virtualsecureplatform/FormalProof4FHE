module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMirror

@[expose] public section
/-!
# Writes through relocated caller references commute with changing frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseStore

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
def overlay (mem after : Heap) : Heap :=
  fun q => if outer q then value push (mem (pop q)) else after q

theorem mirrors (mem after : Heap) : Mirror mem (overlay mem after) := by
  intro r
  rw [overlay,ite_eq_left (outer_push r),pop_push]

theorem locals (mem after : Heap) (d : Nat) :
    overlay mem after (.localSlot d) = after (.localSlot d) := rfl

theorem at_root (h : Mirror before after) (r : Root) (v : Datum) :
    replace after (push r) (value push v) = overlay (replace before r v) after := by
  funext q
  by_cases live : outer q = true
  · have eq := push_pop live
    let j := pop q
    have same : q = push j := eq.symm
    rw [same,overlay,ite_eq_left (outer_push j),pop_push]
    by_cases e : j = r
    · rw [e,HayateRustUllbcStore.root_eq,HayateRustUllbcStore.root_eq]
    · rw [HayateRustUllbcStore.away (fun he => e (injective he)),h j,
        HayateRustUllbcStore.away e]
  · have ne : q ≠ push r := by rintro rfl; exact live (outer_push r)
    rw [overlay,ite_eq_right live,HayateRustUllbcStore.away ne]

theorem aggregate (form : Field) (xs : List Datum) :
    rebuild form (xs.map (value push)) = value push (rebuild form xs) := by
  cases form <;> simp only [rebuild,value,map_eq]

/-- Every write, including a move that clears a slot, has exactly the
    same effect at the relocated address. Local slots are untouched. -/
theorem write (h : Mirror before after) (a : Address) (v : Datum) :
    store after (address push a) (value push v) =
      (store before a v).map (fun mem => overlay mem after) := by
  induction a generalizing v with
  | root r =>
    cases r with
    | global => rfl
    | localSlot d => exact congrArg some (at_root h (.localSlot d) v)
    | allocation d => exact congrArg some (at_root h (.allocation d) v)
  | field base form k ih =>
    rw [address,store,store,h.load]
    cases base.load before with
    | none => rfl
    | some obj =>
      simp only [Option.bind_eq_bind,Option.map_some,Option.bind_some,fields]
      cases obj.fields form with
      | none => rfl
      | some xs =>
        simp only [Option.map_some,Option.bind_some,List.length_map,← List.map_set,aggregate]
        split
        · exact ih _
        · rfl
  | element base k ih =>
    rw [address,store,store,h.load]
    cases base.load before with
    | none => rfl
    | some obj =>
      cases obj <;> try rfl
      all_goals
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,value,map_eq,List.length_map,
          ← List.map_set]
        split
        · rw [← ih]
          simp only [value,map_eq]
        · rfl
  | slice base n ih =>
    cases v <;> try rfl
    rw [address,value,store,store,h.load]
    cases base.load before with
    | none => rfl
    | some obj =>
      cases obj <;> try rfl
      all_goals
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,value,map_eq,List.length_map]
        split
        · rw [← ih]
          simp only [value,map_eq,List.map_append,List.map_drop]
        · rfl
  | staticText | metadata => rfl

theorem changed (h : Mirror before after) (ok : store before a v = some mem) :
    ∃ post, store after (address push a) (value push v) = some post ∧ Mirror mem post :=
  ⟨overlay mem after,by rw [write h,ok,Option.map_some],mirrors _ _⟩

theorem reflected (h : Mirror before after)
    (ok : store after (address push a) (value push v) = some mem) :
    ∃ post, store before a v = some post ∧ Mirror post mem := by
  rw [write h] at ok
  obtain ⟨post,wrote,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨post,wrote,mirrors _ _⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseStore
