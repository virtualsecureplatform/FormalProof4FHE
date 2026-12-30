module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishClosure

@[expose] public section
/-! Ordered Rayon map and collect for 256-element power blocks, including the final suffix. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def chunks (xs : List Pow) : List (List Pow) :=
  if xs = [] then [] else xs.take 256 :: chunks (xs.drop 256)
termination_by xs.length
decreasing_by
  simp only [List.length_drop]
  have h : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  omega

theorem flatten_chunks (xs : List Pow) : (chunks xs).flatten = xs := by
  induction xs using chunks.induct with
  | case1 => rw [chunks,ite_eq_left rfl]; rfl
  | case2 xs h ih =>
    rw [chunks,ite_eq_right h,List.flatten_cons,ih,List.take_append_drop]

def series (cs : List (List Pow)) (j : ℕ) := (cs.map (fun xs => geo xs j)).sum

theorem series_eq (xs : List Pow) : series (chunks xs) = geo xs := by
  have aux (cs : List (List Pow)) : series cs = geo cs.flatten := by
    funext j
    induction cs with
    | nil => rfl
    | cons x cs ih =>
      simp only [series,List.map_cons,List.sum_cons]
      rw [show (cs.map (fun us => geo us j)).sum = _ from ih]
      simp only [geo,List.flatten_cons,List.map_append,List.sum_append]
  rw [aux,flatten_chunks]

def lookup (vs : List V) (i : ℕ) : V := vs[i]?.getD .empty

def collect (cap : V) (cs : List (List Pow)) : Option V := do
  let vs ← cs.mapM (Worker.invoke cap)
  some (.vector vs.length (lookup vs))

def sums (k : ℕ) (cs : List (List Pow)) :=
  lookup (cs.map fun xs => arr k (geo xs))

theorem lookup_sum (k : ℕ) (cs : List (List Pow)) (i : ℕ) (h : i < cs.length) :
    sums k cs i = arr k (geo cs[i]) := by
  rw [sums,lookup,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem collect_eq (k : ℕ) (cs : List (List Pow)) :
    collect (Worker.cap k) cs = some (.vector cs.length (sums k cs)) := by
  have eq : Worker.invoke (Worker.cap k) = fun xs => (pure (arr k (geo xs)) : Option V) :=
    funext (Worker.invoke_eq k)
  rw [collect,eq,List.mapM_pure]
  change some (Cell.vector (List.map (fun xs => arr k (geo xs)) cs).length (sums k cs)) = _
  rw [List.length_map]

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
