module
public import FormalProof4FHE.HasteBoots.HayateJointParts

@[expose] public section
/-! Match the GKR leaves with the BatchFold values at the terminal point. A logical column can pull from a different physical slot if their frozen projected words are equal. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

open HayatePullback (Pull)

structure Lookup (reg : Registry r d g j n) (e : Entry r) (x : HayateCubic.Point (n+1)) where
  pull : Fin g → Pull e.1.terms e.1.queries e.1.width
  weights : ∀ i, (pull i).matchesAt e.2 (reg.low x)

namespace Lookup

variable {reg : Registry r d g j n} {e : Entry r} {x : HayateCubic.Point (n+1)}
    (v : Lookup reg e x) {i : Fin 6} {a : Setup} {y : Word i r}

def addresses (y : Word i r) :=
  ∀ h l, y l (e.2.addr (v.pull h).slot) = y l (reg.addr h)

def values : reg.data.Values := fun l h =>
  ((reg.tasks l).source h).value reg.layout (List.ofFn x) d
    (fun z => (v.pull z).value e.2)

theorem authentic (out : Output j n) (v : Lookup reg e out.tree.point) {u : Tuple r}
    (good : Good liveRoots a) (located : v.addresses y)
    (mem : u ∈ (pool a i y).list) (claims : Claims d e u) :
    reg.data.authentic v.values out u := by
  have fit : reg.layout.split + reg.layout.gates ≤ (List.ofFn out.tree.point).length := by
    simpa using reg.fit
  have hd : d ≤ (reg.layout.point (List.ofFn out.tree.point)).length := by
    rw [reg.layout.length _ fit,List.length_ofFn]
    exact reg.split
  have len : (reg.low out.tree.point).length = d := by
    rw [Registry.low,List.length_take,min_eq_left hd]
  intro l h
  apply ((reg.tasks l).source h).eval reg.layout _ fit hd (reg.rows u)
  intro z
  have eq := (v.pull z).eval e.2 (Trace.rows (d := d) u)
    _ (v.weights z) (by rw [len]; exact claims _)
  have same : Trace.rows (d := d) u (e.2.addr (v.pull z).slot) =
      Trace.rows (d := d) u (reg.addr z) := by
    simp only [Trace.rows,aliases good mem (located z)]
  rw [same] at eq
  exact eq

end Lookup
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
