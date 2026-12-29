module
public import FormalProof4FHE.HasteBoots.HayateHalting

@[expose] public section
/-!
# Lookup positions in the complete verifier replay

Index the two consecutive field challenges of each job directly in
the raw tape list. The indices are independent of the candidate pool,
multiplicities, and subsequent openings. They apply to an arbitrary
completion of a proof prefix on an early stopping path.
-/
namespace FormalProof4FHE.HasteBoots.HayatePositions

open HayateProfiles (Tape)
open HayateScript (Script)
open HayateQuantumFold (scalar)
open HayateGrand (draw Job)
open HayateCubic (Pool)
open HayateRole (Role calls)
open HayateOrder (Transcript)
open HayateAddress (Leaf)
open HayateInterrupt (interrupted preserves)
open HayateTable (publicRow)
open Quantum
open scoped Classical
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {A B I D X Y : Type} {W : QReg → Type} {bs cs xs ys : List Bool}
    {n j r d g : ℕ}

theorem bind (p : Script A bs) (more : A → Script B cs) (ts : List Tape) :
    (p.bind more).run ts = (more (p.run ts)).run (ts.drop bs.length) := by
  induction p generalizing ts with
  | done x => rfl
  | ask t cap step ih =>
    rw [Script.bind,Script.run,Script.run,ih,List.length_cons]
    cases ts <;> simp

theorem map (p : Script A bs) (more : A → B) (ts : List Tape) :
    (p.map more).run ts = more (p.run ts) := by
  induction p generalizing ts with
  | done x => rfl
  | ask t cap step ih => rw [Script.map,Script.run,Script.run,ih]

def coin (ts : List Tape) (k : ℕ) := scalar ((ts.drop k).headD 0)

theorem shift (ts : List Tape) (a b : ℕ) :
    coin (ts.drop a) b = coin ts (a+b) := by simp only [coin,List.drop_drop]

theorem job (p : Pool I) (job : Job I n) (cap : n ≤ 31) (ts : List Tape) :
    (Job.play p job cap).run ts = (coin ts 0,coin ts 1) := by
  cases ts <;> rfl

theorem pairs (p : Pool I) (cap : n ≤ 31) (u : Fin j → Job I n)
    (ts : List Tape) (k : Fin j) :
    (draw p cap j u).run ts k = (coin ts (2*k.val), coin ts (2*k.val+1)) := by
  induction j generalizing ts with
  | zero => exact Fin.elim0 k
  | succ j ih =>
    rw [draw,bind,map]
    cases k using Fin.cases with
    | zero => rw [Fin.cons_zero,job]; rfl
    | succ k =>
      rw [Fin.cons_succ,ih,shift,shift,Fin.val_succ]
      have e : [false,false].length = 2 := rfl
      rw [e,show 2+2*k.val = 2*(k.val+1) by omega,
        show 2+(2*k.val+1) = 2*(k.val+1)+1 by omega]

theorem gkr (p : Pool I) (s : HayateGkr.Data I j n) (ts : List Tape) (k : Fin (j+1)) :
    ((s.play p).run ts).coins k = (coin ts (2*k.val),coin ts (2*k.val+1)) := by
  erw [HayateGkr.Data.play,bind,map]
  exact pairs p s.height s.tasks ts k

theorem role (v : Role r d g j n bs X Y xs ys) (ts : List Tape) (k : Fin (j+1)) :
    (v.play.run ts).out.coins k =
      (coin ts (xs.length+2*k.val),coin ts (xs.length+2*k.val+1)) := by
  erw [Role.play,bind,bind,bind,map]
  change (((v.registry _).data.play v.pool).run (ts.drop xs.length)).coins k = _
  rw [gkr,shift,shift,Nat.add_assoc]

abbrev Slot (j n d : ℕ) (bs xs ys : List Bool) := Fin (calls j n d bs xs ys).length

theorem room (k : Fin (j+1)) :
    xs.length + 2*k.val + 1 < (calls j n d bs xs ys).length := by
  simp only [calls,HayateGkr.calls,List.length_append,List.length_replicate]
  omega

def first (k : Fin (j+1)) : Slot j n d bs xs ys :=
  ⟨xs.length+2*k.val, Nat.lt_of_succ_lt (room k)⟩

def second (k : Fin (j+1)) : Slot j n d bs xs ys :=
  ⟨xs.length+2*k.val+1,room k⟩

theorem response (t : Transcript D W bs) (f : D → Tape) (l : Leaf W) (i : Fin bs.length) :
    coin (t.schedule.raw f l) i.val = scalar (f (t.query i f l)) := by
  have lt : i.val < (t.schedule.raw f l).length := by rw [t.schedule.length]; exact i.isLt
  rw [coin,List.drop_eq_getElem_cons lt]
  simp only [HayateAddress.Schedule.raw,List.getElem_ofFn,List.headD_cons]
  rfl

variable (t : Transcript D W (calls j n d bs xs ys)) (f : D → Tape) (l : Leaf W)
    (v : Role r d g j n bs X Y xs ys)

theorem pair (k : Fin (j+1)) :
    (v.play.run (t.schedule.raw f l)).out.coins k =
      (scalar (f (t.query (first k) f l)),scalar (f (t.query (second k) f l))) := by
  rw [role,← response t f l (first k),← response t f l (second k)]
  rfl

theorem retry
    (keep : ∀ k : Fin (j+1), preserves t (second k) (first k) f l)
    (legal : ∀ k a, publicRow (List.ofFn
      (((v.registry (v.play.run (t.schedule.raw f l)).x).data.tasks k).table a)))
    (failed : HayateGrand.retry (v.registry (v.play.run (t.schedule.raw f l)).x).data.tasks
      (v.play.run (t.schedule.raw f l)).out.coins) :
    interrupted t f l := by
  obtain ⟨k,h⟩ := failed
  rw [pair] at h
  exact HayateTable.reciprocal t f l (second k) (first k) rfl (keep k) _ (legal k) h

end
end FormalProof4FHE.HasteBoots.HayatePositions
