module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeClosures

@[expose] public section
/-! Array iteration and array::from_fn visit indices in increasing
order. In particular the scalar fallback concatenates the logs from the
executed callbacks, including repeated messages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

def tab {α : Type} (f : ℕ → α) : List α := List.ofFn fun i : Fin 8 => f i.val

theorem tab_len {α : Type} (f : ℕ → α) : (tab f).length = 8 := List.length_ofFn

theorem tab_map {α β : Type} (p : α → β) (f : ℕ → α) :
    (tab f).map p = tab (p ∘ f) := List.map_ofFn

def atOr {α : Type} (xs : List α) (d : α) (i : ℕ) := xs[i]?.getD d

theorem tab_atOr {α : Type} (xs : List α) (d : α) (len : xs.length = 8) :
    tab (atOr xs d) = xs := by
  apply List.ext_getElem
  · rw [tab_len,len]
  · intro i left right
    simp only [tab,List.getElem_ofFn,atOr,List.getElem?_eq_getElem right,Option.getD_some]

def check (g : ℕ → V) (cap : V) : Option Bool :=
  (tab g).allM (equal cap)

def same (xs : List Input) : Bool :=
  xs.all fun u => decide (u.length = (atOr xs [] 0).length)

theorem check_map (xs : List Input) (p : V → Option Bool) :
    (xs.map bytes).allM p = xs.allM (p ∘ bytes) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.allM_cons,Function.comp_apply,ih]

theorem check_eq (f : ℕ → Input) :
    check (bytes ∘ f) (wrap (lanes (bytes ∘ f))) = some (same (tab f)) := by
  let p := fun x : Input => decide (x.length = (f 0).length)
  have he : equal (wrap (lanes (bytes ∘ f))) ∘ bytes =
      fun x => (pure (p x) : Option Bool) := funext (equal_eq f)
  unfold check
  rw [← tab_map,check_map,he,List.allM_pure]
  rfl

def many (cap : V) : Option (List Digest) := (List.finRange 8).mapM (pack cap)

theorem many_eq (f : ℕ → Digest) :
    many (wrap (lanes (raw ∘ f))) = some (tab f) := by
  have he : pack (wrap (lanes (raw ∘ f))) =
      fun i => (pure (f i.val) : Option Digest) := funext (pack_eq f)
  unfold many tab
  rw [he,List.mapM_pure,List.ofFn_eq_map]
  rfl

def fallback (H : Hash) (cap : V) : Option (List Digest × List Input) := do
  let pairs ← (List.finRange 8).mapM (single H cap)
  pure (pairs.map Prod.fst,pairs.flatMap Prod.snd)

theorem fallback_eq (H : Hash) (f : ℕ → Input) :
    fallback H (wrap (lanes (bytes ∘ f))) = some ((tab f).map H,tab f) := by
  have he : single H (wrap (lanes (bytes ∘ f))) =
      fun i => (pure (H (f i.val),[f i.val]) : Option (Digest × List Input)) :=
    funext (single_eq H f)
  unfold fallback tab
  rw [he,List.mapM_pure,List.ofFn_eq_map]
  rfl

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
