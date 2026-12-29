module
public import FormalProof4FHE.HasteBoots.HayateRepresentable
public import FormalProof4FHE.HasteBoots.HayateRole

@[expose] public section
/-!
# Recovering the terminal GKR point from the response history

The last product layer draws a batch scalar, the sumcheck challenges
and a fold scalar. The fold scalar is the *first* coordinate. This
description works for every choice of source pool, task messages and
prover path. The prefix lemma allows a decoder to compute the point as
soon as the layer ends.
-/
namespace FormalProof4FHE.HasteBoots.HayatePointTape

open HayateGoldSix (K)
open HayateCubic (Point Pool Msgs Bank)
open HayateProductLayer (Level Claims Proof)
open HayateQuantumFold (scalar)
open HayateProfiles (Tape)
open HayateRepresentable (serial mapped taken)
open HayateRole (Role)
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

variable {I : Type} {j k n : ℕ}

def coordinates : (k : ℕ) → List Tape → Point k
  | 0, _ => Fin.elim0
  | k+1, l => Fin.cons (scalar (l.headD 0)) (coordinates k l.tail)

def layer (k : ℕ) (l : List Tape) : Point (k+1) :=
  Fin.cons (scalar ((l.tail.drop k).headD 0)) (coordinates k l.tail)

def tree : (n : ℕ) → List Tape → Point (n+1)
  | 0, l => Fin.cons (scalar (l.headD 0)) Fin.elim0
  | n+1, l => layer (n+1) (l.drop (HayateProductTree.calls n).length)

def terminal (j n : ℕ) (l : List Tape) : Point (n+1) := tree n (l.drop (2*(j+1)))

def point (early j n : ℕ) (l : List Tape) : Point (n+1) :=
  terminal j n (l.drop early)

variable (p : Pool I)

theorem ask (bad : I → K → Prop)
    (price : ∀ i ∈ p.list, (Finset.univ.filter (bad i)).card ≤ 2^53) (l : List Tape) :
    (p.ask bad price).run l = scalar (l.headD 0) := by
  rw [Pool.ask,mapped]
  rfl

theorem draw (m : Msgs k) (s : I → Bank j) (l : List Tape) :
    (HayateCubic.draw p k m s).run l = coordinates k l := by
  induction k generalizing l s with
  | zero => rfl
  | succ k ih =>
    rw [HayateCubic.draw,serial,mapped,ask,ih,coordinates]
    cases l <;> rfl

theorem layer_run (u : Proof (j+1) k) (r : Point k) (cur : Claims (j+1))
    (v : I → Level (j+1)) (jobs : j ≤ 2^53) (l : List Tape) :
    ((Proof.play p u r cur v jobs).run l).point = layer k l := by
  rw [Proof.play,serial,serial,mapped,ask,draw,ask,List.length_replicate]
  cases l <;> rfl

theorem tree_run (jobs : j ≤ 2^53) (target : Claims (j+1))
    (a : HayateProductTree.Path (j+1) n) (v : I → Level (j+1)) (l : List Tape) :
    ((HayateProductTree.play p jobs target a v).run l).point = tree n l := by
  cases a with
  | top child =>
    erw [HayateProductTree.play,mapped,ask]
    rfl
  | step prev u =>
    erw [HayateProductTree.play,serial,mapped]
    exact layer_run _ _ _ _ _ _ _

theorem data (s : HayateGkr.Data I j n) (l : List Tape) :
    ((s.play p).run l).tree.point = terminal j n l := by
  erw [HayateGkr.Data.play,serial,mapped,List.length_replicate]
  exact tree_run _ _ _ _ _ _

variable {X Y : Type} {r d g : ℕ} {bs xs ys : List Bool}
    (a : Role r d g j n bs X Y xs ys)

theorem role (l : List Tape) :
    (a.play.run l).out.tree.point = point xs.length j n l := by
  erw [Role.play,serial,serial,serial,mapped]
  exact data _ _ _

theorem at_prefix (l : List Tape) {i : ℕ}
    (enough : xs.length + (HayateGkr.calls j n).length ≤ i) :
    (a.play.run l).out.tree.point = point xs.length j n (l.take i) := by
  let s := (a.registry (a.early.play.run l)).data
  have h := taken (s.play a.pool) (l.drop xs.length) (i-xs.length) (by omega)
  rw [← List.drop_take] at h
  rw [role,point,point,← data a.pool s,← data a.pool s,h]

end
end FormalProof4FHE.HasteBoots.HayatePointTape
