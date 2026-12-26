module
public import FormalProof4FHE.TFHE.PBSForwardHit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Forward
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "L" => Hybrid.localCost t d bits rows os
local notation "C" => Hybrid.shared t d bits rows os
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

def visited (a : Batch (n+1)) :=
  (Stopped.trace t d (a.1,a.2.2.1,a.2.2.2.2) (Hybrid.source bits)
    (Circuit.inputs bits a.1 a.2.1) a.2.2.2.1 os).map Prod.fst

def settled (a : Batch (n+1)) :=
  Tilt.failure bits t d os a ∧ History.independent (visited t d bits os a)

def dependent (a : Batch (n+1)) :=
  Tilt.failure bits t d os a ∧ ¬History.independent (visited t d bits os a)

def paid := Measure.real (stockLaw rows (n+1)) (Set.ofPred (settled t d bits os))
def residual := Measure.real (stockLaw rows (n+1)) (Set.ofPred (dependent t d bits os))

theorem partition : F = paid t d bits rows os + residual t d bits rows os := by
  let A := Set.ofPred (settled t d bits os)
  let B := Set.ofPred (dependent t d bits os)
  have h : Set.ofPred (Tilt.failure bits t d os) = A ∪ B :=
    Set.ext fun _ => ⟨fun hp => (Classical.em _).imp (And.intro hp) (And.intro hp),
      fun hh => hh.elim And.left And.left⟩
  have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  rw [h,measureReal_union hd (Set.to_countable B).measurableSet]
  rfl

def weight (o : Op) (tail : List Op) :=
  Hybrid.mean rows fun x : Hybrid.Base n => debit t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os o tail

theorem pays (o : Op) (tail : List Op) :
    weight t d bits rows os o tail ≤ Hybrid.payment t d bits rows os o tail :=
  Hybrid.mean_le rows fun _ => debit_le _ _ _ _ _ _ _ _

theorem paid_eq (hd : 42 ≤ d) :
    paid t d bits rows os =
      Hybrid.mean rows fun x : Hybrid.Base n =>
        𝔼 W, flag (hit t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os W) := by
  rw [paid,Hybrid.probability]
  simp only [settled,Hybrid.correct t d bits hd]
  rfl

theorem step (hd : 42 ≤ d) (o : Op) (tail : List Op) :
    paid t d bits rows (o::os) =
      paid t d bits rows os + weight t d bits rows os o tail := by
  simp only [paid_eq t d bits rows _ hd,payment_step,Finset.expect_add_distrib,Hybrid.mean_add]
  rw [weight]
  apply congrArg (fun u : ℝ => (Hybrid.mean rows fun x : Hybrid.Base n =>
    𝔼 W, flag (hit t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os W)) + u)
  apply congrArg (Hybrid.mean rows)
  funext x
  exact cost t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os o tail

theorem unfold_paid (hd : 42 ≤ d) (bs : List Op) :
    paid t d bits rows (bs.reverse ++ os) =
      paid t d bits rows os + Hybrid.accumulate (weight t d bits rows) bs os := by
  induction bs generalizing os with
  | nil => simp [Hybrid.accumulate]
  | cons o bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,step t d bits rows os hd o bs.reverse,
      Hybrid.accumulate,add_assoc]

theorem compare (bs : List Op) :
    Hybrid.accumulate (weight t d bits rows) bs os ≤
    Hybrid.accumulate (Hybrid.payment t d bits rows) bs os := by
  induction bs generalizing os with
  | nil => rw [Hybrid.accumulate,Hybrid.accumulate]
  | cons o bs ih =>
    rw [Hybrid.accumulate,Hybrid.accumulate]
    exact add_le_add (pays t d bits rows os o _) (ih _)

theorem formula (hd : 42 ≤ d) :
    paid t d bits rows os = Hybrid.accumulate (weight t d bits rows) os.reverse [] := by
  have he : paid t d bits rows [] = 0 := by
    rw [paid_eq t d bits rows [] hd]
    simp [Hybrid.mean,hit,Hybrid.fails]
  simpa only [he,zero_add,List.reverse_reverse,List.append_nil] using
    unfold_paid t d bits rows [] hd os.reverse

theorem paid_le (hd : 42 ≤ d) : paid t d bits rows os ≤ L := by
  rw [formula t d bits rows os hd]
  exact compare t d bits rows [] os.reverse
end Circuit.Forward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
