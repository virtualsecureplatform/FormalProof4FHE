module
public import FormalProof4FHE.HasteBoots.HayateJointSinglePBS
public import FormalProof4FHE.HasteBoots.HayateNativePrefix

@[expose] public section
/-! A single annotated script for the algebraic checks in one
role, including sparse BatchFold. The opening point and targets
are used only at termination. -/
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

open HayateGuide (Guide mapped)
open HayatePresentation (View)
open HayateStagePrefix (Size)
open HayateComponentPrefix (Group pair)
open HayateHalting (Fits)

variable {i : Fin 6} {a : Setup} {P : Type}

namespace Replay

def bill (j n d : ℕ) (xs ys : List Bool) :=
  calls j n xs ys ++ List.replicate (d+2) false

structure Input (P : Type) (i : Fin 6) (r : ℕ) where
  body : P
  data : Channel i r
  size : Size
  batch : size.Sparse (stage i).K.log2 r

def Input.group (w : Input P i r) (a : Setup) : Group r P :=
  (pool a i w.data.word,w.body)

abbrev Returned (r : ℕ) := Entry r × Prop

def last (a : Setup) (s : Size) (c : Channel i r) (b : s.Sparse (stage i).K.log2 r) :
    Script (Returned r) (List.replicate ((stage i).K.log2+2) false) :=
  (Batch.program a c.word b).map fun p =>
    (Batch.entry p,p.finalState.check ∧ Batch.PointMatches p c.point ∧ c.values = p.opened)

variable (v : P → Role r (stage i).K.log2 g j n X Y xs ys) (a : Setup)

def play (w : Input P i r) : Script (Result X Y j n × Returned r)
    (bill j n (stage i).K.log2 xs ys) :=
  ((v w.body).play (w.group a).1).bind fun z =>
    (last a w.size w.data w.batch).map (Prod.mk z)

def accepts (w : Input P i r) (res : Result X Y j n × Returned r) :=
  let u := v w.body
  u.retry res.1 ∨ res.2.2 ∧ u.checks (w.group a).1 res.1 res.2.1 ∧
    u.located res.1 w.data.word res.2.1

theorem verifies {log : Log} {w : Input P i r} {res : Result X Y j n × Returned r}
    (run : Runs log (play v a w) res) (ok : accepts v a w res) :
    (v w.body).verifies res.1 w.data a log := by
  obtain ⟨z,front,tail⟩ := run.bind
  obtain ⟨out,k,rfl⟩ := tail.map
  obtain ⟨p,hp,rfl⟩ := k.map
  refine ⟨front,?_⟩
  rcases ok with retry | ⟨⟨term,point,values⟩,check,linked⟩
  · exact .inl retry
  exact .inr ⟨_,_,_,_,w.batch,p,hp,term,point,values,check,linked⟩

theorem current (s : Size) (c : Channel i r) (b e : s.Sparse (stage i).K.log2 r)
    (past : List HayateProfiles.Tape) (early : past.length < (stage i).K.log2+2)
    (h : HayateBatchPrefix.fixed b e past.length) :
    ((last a s c b).current past).bad = ((last a s c e).current past).bad := by
  unfold last Batch.program
  simp only [mapped]
  apply HayateBatchPrefix.loop_eq _ _ _ early
  intro l hl x
  exact congrArg HayateChecks.draw (Batch.prefix_eq a c.word b e l (hl.symm ▸ h) x)

abbrev Final (i : Fin 6) (r : ℕ) (s : Size) := Channel i r × s.Sparse (stage i).K.log2 r

def opening (s : Size) :
    Guide (fun w : Final i r s => last a s w.1 w.2) where
  Data := Word i r × HayateReadOpening.Query r s × (Fin (stage i).K.log2 → K × K)
  view z past := (z.1.word,HayateBatchPrefix.visible z.2 past.length)
  determined := by
    rintro ⟨⟨y,x,t⟩,b⟩ ⟨⟨y',x',t'⟩,e⟩ past h eq
    obtain ⟨eq,known⟩ := Prod.mk.inj eq
    dsimp only at eq
    subst y'
    rw [List.length_replicate] at h
    refine (current a s ⟨y,x,t⟩ b e past h (HayateBatchPrefix.known b e _ known)).trans ?_
    simp only [last,mapped]

abbrev Early := Guide (fun x : Group r P => ((v x.2).early x.1).play)

abbrev Late := Guide (fun z : (Group r P × X) × Output j n =>
  ((v z.1.1.2).late z.1.1.1 z.1.2 z.2).play)

def view (before : Early v) (after : Late v) (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    View (play v a) := by
  let lookup := (HayateGkrPrefix.guide width height).pull (fun z : Group r P × X =>
    (z.1.1,((v z.1.2).registry z.2).data))
  let main : View (fun z : Group r P => (v z.2).play z.1) :=
    (View.direct before).bind _ ((View.direct lookup).bind _
      ((View.direct after).map (fun z y => (⟨z.1.2,z.2,y⟩ : Result X Y j n))))
  let op := Guide.family (fun s (w : Final i r s) => last a s w.1 w.2) (opening a)
  refine (main.pull (fun z : Input P i r => z.group a)).bind _ ?_
  exact ((View.direct op).pull (fun z : Input P i r × Result X Y j n =>
      ⟨z.1.size,z.1.data,z.1.batch⟩)).map (fun z => Prod.mk z.2)

end Replay
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
