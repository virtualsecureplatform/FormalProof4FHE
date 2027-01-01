module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalChecks
public import FormalProof4FHE.HasteBoots.HayateRustSeries

@[expose] public section
/-! Run each circuit component on its own recorded draws with the same registered opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open HayateProfiles (Tape)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateRustSeries (flatten)
open HayateRepresentable (serial mapped)
open HayateRustAccess (page)
open InputIndexedOracle (World)
open Wire (Bytes)

namespace Circuit.Part
variable {r d n : ℕ} {xs ys : List Bool} {X Y : Type}
    {p : Pool (Tuple r)} {w : World} {e : Entry r} {ds ls : List Bytes}

/-- A checked component consumes exactly its allotment. No assumption
on the following draws is needed to use the resulting certificates. -/
structure Verified (a : Part p d X xs) (w : World) (ds : List Bytes) (e : Entry r) : Prop where
  size : ds.length = xs.length
  valid : ∀ rest, let res := a.play.run (ds.map (page w) ++ rest)
                  a.check res ∧ a.linked res e

theorem Verified.serially {a : Part p d X xs} {f : X → Part p d Y ys}
    (one : a.Verified w ds e)
    (two : ∀ rest, (f (a.play.run (ds.map (page w) ++ (ls.map (page w) ++ rest)))).Verified w ls e) :
    (a.thenDo f).Verified w (ds ++ ls) e := by
  refine ⟨by rw [List.length_append,List.length_append,one.size,(two []).size],?_⟩
  intro rest
  dsimp only [thenDo]
  rw [List.map_append,List.append_assoc,serial,mapped,←one.size,
    ←List.length_map (f := page w),List.drop_left]
  have early := one.valid (ls.map (page w) ++ rest)
  have late := (two rest).valid rest
  exact ⟨⟨early.1,late.1⟩,early.2,late.2⟩

theorem Verified.array {a : Fin n → Part p d X xs} {blocks : Fin n → List Bytes}
    (each : ∀ i, (a i).Verified w (blocks i) e) :
    (Part.array a).Verified w (flatten blocks) e := by
  have sizes (i : Fin n) := (each i).size
  refine ⟨by rw [HayateRustSeries.length sizes,(HayateCollect.counts xs n).1],?_⟩
  intro rest
  dsimp only [Part.array]
  rw [HayateRustSeries.mapped]
  have one (i : Fin n) := HayateRustSeries.computation (fun i => (a i).play)
    (fun i => (blocks i).map (page w)) (by intro j; rw [List.length_map,sizes]) rest i
  constructor
  · intro i
    obtain ⟨suffix,eq⟩ := one i
    rw [eq]
    exact ((each i).valid suffix).1
  intro i
  obtain ⟨suffix,eq⟩ := one i
  rw [eq]
  exact ((each i).valid suffix).2

end Circuit.Part

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
