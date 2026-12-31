module
public import FormalProof4FHE.HasteBoots.HayateJointChainedPQ
public import FormalProof4FHE.HasteBoots.HayateNativeReader

@[expose] public section
/-! Pre-opening data needed at a single draw. The lookup
uses the currently announced product-tree path. Future messages
are absent from each presentation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

structure Fields (task : Spec i k goal) where
  Intro : Type
  Final : Type
  introAt : task.P → ℕ → Intro
  finalAt : task.P → ℕ → Final
  early : ∀ p q (s : Pool (Tuple task.r)) (l : List HayateProfiles.Tape),
    introAt p l.length = introAt q l.length →
    task.front.view (s,p) l = task.front.view (s,q) l
  late : ∀ p q (s : Pool (Tuple task.r)) (l : List HayateProfiles.Tape)
    (x y : task.X) (z w : Output task.j task.n),
    finalAt p l.length = finalAt q l.length →
    task.back.view (((s,p),x),z) l = task.back.view (((s,q),y),w) l

abbrev Lookup (task : Spec i k goal) :=
  (Fin (task.j+1) → HayateGrand.Job (Tuple task.r) (task.n+1)) ×
    Option (HayateProductTree.Path (task.j+1) task.n)

def jobs (task : Spec i k goal) (a : Setup) (p : task.P) (l : List HayateProfiles.Tape) :=
  let v := task.role p
  (v.registry ((v.early (pool a i 0)).play.run l)).data

theorem fixed_jobs (ind : task.independent) (a : Setup) (p : task.P) (l : List HayateProfiles.Tape)
    (y : Word i task.r) :
    let v := task.role p
    (v.registry ((v.early (pool a i y)).play.run l)).data = jobs task a p l := by
  dsimp only [jobs]
  rw [(ind p).first _ (pool a i 0)]

namespace Fields
variable (g : Fields task)

abbrev News := g.Intro ⊕ Lookup task ⊕ g.Final

def present (a : Setup) (body : task.P) (l : List HayateProfiles.Tape) : g.News :=
  let after := l.drop task.xs.length
  let span := (HayateGkr.calls task.j task.n).length
  if l.length < task.xs.length then .inl (g.introAt body l.length)
  else .inr (if after.length < span then .inl (announced (jobs task a body l) after.length)
    else .inr (g.finalAt body (after.drop span).length))

theorem agrees (ind : task.independent) (a : Setup) (p q : task.P) (l : List HayateProfiles.Tape)
    (eq : g.present a p l = g.present a q l) :
    circuit task a p l = circuit task a q l := by
  funext y
  unfold present at eq
  unfold circuit
  dsimp only at eq ⊢
  by_cases first : l.length < task.xs.length
  · erw [ite_eq_left first,ite_eq_left first] at eq ⊢
    rw [g.early p q _ l (Sum.inl.inj eq)]
  erw [ite_eq_right first,ite_eq_right first] at eq ⊢
  have mid := Sum.inr.inj eq
  by_cases second : (l.drop task.xs.length).length < (HayateGkr.calls task.j task.n).length
  · erw [ite_eq_left second,ite_eq_left second] at mid ⊢
    rw [fixed_jobs ind a p l y,fixed_jobs ind a q l y]
    rw [HayateBranches.agreed _ _ _ _ _ _ (Sum.inl.inj mid)]
  erw [ite_eq_right second,ite_eq_right second] at mid ⊢
  apply congrArg Sum.inl
  apply congrArg Sum.inr
  apply congrArg Sum.inr
  apply congrArg (Prod.mk _)
  exact g.late p q _ _ _ _ _ _ (Sum.inr.inj mid)

end Fields

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
