module
public import FormalProof4FHE.HasteBoots.HayatePointTape
public import FormalProof4FHE.HasteBoots.HayateSingle
public import FormalProof4FHE.HasteBoots.HayateDeferredParser

@[expose] public section
/-!
# Gate coordinates and local points of the PQ128 roles

The rotation tree inserts the gate bits just above the round. The
switching tree inserts them above all local bits. The one-gate profiles
have no gate coordinates, including the stacked prefix variant.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupPoint

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateNative (Batch)
open HayateRole (Role)
open HayateStack (Layout roundOuter switching)
open HayateDeferredParser (dimension)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def early (lift : Bool) (k : ℕ) :=
  if lift then
    if k = 1 then HayateSingle.mainEarly.length else HayateSchedule.mainEarly.length
  else
    if k = 1 then HayateSingle.keyEarly.length else (HayateSchedule.keyEarly k).length

def jobs (lift : Bool) := if lift then 17 else 12
def depth (lift : Bool) (e : ℕ) := (if lift then 20 else 10) + e
def layout (lift : Bool) (e : ℕ) := if lift then roundOuter e else switching e

def time (lift : Bool) (k e : ℕ) :=
  early lift k + (HayateGkr.calls (jobs lift) (depth lift e)).length

def full (lift : Bool) (k e : ℕ) (l : List Tape) :=
  List.ofFn (HayatePointTape.point (early lift k) (jobs lift) (depth lift e) l)

def coords (lift : Bool) (k e : ℕ) (l : List Tape) :=
  (layout lift e).point (full lift k e l)

def gates (lift : Bool) (k e : ℕ) (l : List Tape) :=
  (layout lift e).index (full lift k e l)

theorem single :
    early true 1 = 19 ∧ early false 1 = 17 := by decide

theorem multiple (b : Batch) :
    early true b.gates = HayateSchedule.mainEarly.length ∧
    early false b.gates = (HayateSchedule.keyEarly b.gates).length := by
  have h : b.pred ≠ 0 := by have := b.multiple; omega
  simp [early,h]

theorem batched (b : Batch) :
    early true b.gates = 115 ∧ early false b.gates = b.gates*8+55 := by
  rw [(multiple b).1,(multiple b).2]
  simp only [HayateSchedule.mainEarly,HayateSchedule.keyEarly,List.length_append,
    (HayateCollect.counts _ _).1,(HayateProducts.count _).1,List.length_replicate]
  trivial

variable (lift : Bool) (k e : ℕ) (l : List Tape)

theorem fits :
    (layout lift e).split + (layout lift e).gates ≤ (full lift k e l).length := by
  cases lift <;> simp only [layout,full,depth,List.length_ofFn,roundOuter,switching,
    Bool.false_eq_true,↓reduceIte] <;> omega

theorem length :
    (coords lift k e l).length = (if lift then 21 else 11) ∧
    (gates lift k e l).length = e := by
  have h := fits lift k e l
  have a := (layout lift e).length _ h
  unfold coords gates
  rw [a,Layout.index,List.length_take,List.length_drop,min_eq_left (by omega)]
  cases lift <;> simp [full,depth,layout,switching,roundOuter] <;> omega

theorem low : 4 ≤ dimension lift ∧ dimension lift ≤ (coords lift k e l).length := by
  rw [(length lift k e l).1]
  cases lift <;> decide

theorem direct : coords lift 1 0 l = full lift 1 0 l ∧ gates lift 1 0 l = [] := by
  cases lift <;> simp [coords,gates,layout,roundOuter,switching,Layout.point,Layout.index]

variable {r d g : ℕ} {X Y : Type} {bs xs ys : List Bool}

theorem observed (a : Role r d g (jobs lift) (depth lift e) bs X Y xs ys)
    (start : xs.length = early lift k) {i : ℕ} (ready : time lift k e ≤ i) :
    List.ofFn (a.play.run l).out.tree.point = full lift k e (l.take i) := by
  rw [HayatePointTape.at_prefix a l (i := i) (by rw [start]; exact ready),start]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateLookupPoint
