module
public import FormalProof4FHE.HasteBoots.HayateSubmitted
public import FormalProof4FHE.HasteBoots.HayateBranches

@[expose] public section
/-!
# Public data of the three phases before an opening

Compare submitted data independently of the partial hash database.
The same initial commitments will induce the same candidate pool.
The earlier challenge values needed for the GKR job description
are unchanged when this candidate pool is replaced.
-/
namespace FormalProof4FHE.HasteBoots.HayateSubmissions

open HayateProfiles (Tape)
open HayateRole (Role)
open HayateRolePrefix (Early Late Seen)
open HayateStage (Stage)
open HayateStagePrefix (Format)
open HayateNamed (Schema)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update pool)
open HayateParcel (Parcel)
open HayateGkr (Output)
open HayateLabels (printer)
open HayatePublication (Policy project Index)
open HayateHistory (Page)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateNative (Batch Fused Prefixed Switching)
open HayateNativePrefix
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}

structure Fields (u : Update cert) (a : Early v) (b : Late v) where
  Intro : Type
  Final : Type
  introData : P → ℕ → Intro
  finalData : P → ℕ → Final
  restored : ∀ s p, (v (u.put s p)).pool = pool s
  early : ∀ p q s t l, pool s = pool t → introData p l.length = introData q l.length →
    a.view (u.put s p) l = a.view (u.put t q) l
  late : ∀ p q s t x y z w l, pool s = pool t → finalData p l.length = finalData q l.length →
    b.view ((u.put s p,x),z) l = b.view ((u.put t q,y),w) l

def jobs (p : P) (l : List Tape) :=
  ((v p).registry ((v p).early.play.run l)).data

theorem registry (u : Update cert) (p : P) (s : Stage d r bs) (l : List Tape) :
    jobs (v := v) (u.put s p) l = jobs (v := v) p l := by
  unfold jobs
  rw [← (u.keeps s p).registry,← (u.keeps s p).early l]

variable (f : Fields u a b)

theorem lookup (width : j+1 ≤ 18) (height : n+1 ≤ 31)
    (p q : P) (s t : Stage d r bs) (l : List Tape) (head : pool s = pool t)
    (eq : HayateBranches.announced (jobs (v := v) p l) (l.drop xs.length).length =
      HayateBranches.announced (jobs (v := v) q l) (l.drop xs.length).length)
    (f : Fields u a b) :
    (HayateGkrPrefix.guide width height).view
        ((v (u.put s p)).pool,jobs (v := v) (u.put s p) l) (l.drop xs.length) =
      (HayateGkrPrefix.guide width height).view
        ((v (u.put t q)).pool,jobs (v := v) (u.put t q) l) (l.drop xs.length) := by
  rw [registry,registry,f.restored,f.restored,head]
  exact HayateBranches.agreed _ _ _ _ _ _ eq

def presented {Z : Type} (stage : ℕ → Z) (p : P) (l : List Tape) :=
  let after := l.drop xs.length
  let tail := after.drop (HayateGkr.calls j n).length
  if l.length < xs.length then Sum.inl (f.introData p l.length)
  else Sum.inr (if after.length < (HayateGkr.calls j n).length then
    Sum.inl (HayateBranches.announced (jobs (v := v) p l) after.length)
  else Sum.inr (if tail.length < ys.length then Sum.inl (f.finalData p tail.length)
    else Sum.inr (stage (tail.drop ys.length).length)))

variable (fmt : Format d r bs) (width : j+1 ≤ 18) (height : n+1 ≤ 31)

theorem publish_early {Z : Type} (op oq : ℕ → Z) (p q : P) (s t : fmt.Packet) (l : List Tape)
    (early : l.length < xs.length)
    (head : pool (fmt.stage s) = pool (fmt.stage t))
    (eq : presented f op p l = presented f oq q l) :
    (printer v a b fmt width height).data (u.put (fmt.stage s) p) s l =
      (printer v a b fmt width height).data (u.put (fmt.stage t) q) t l := by
  unfold presented at eq
  dsimp only at eq
  simp only [printer,HayateLabels.step]
  erw [ite_eq_left early,ite_eq_left early] at eq ⊢
  exact congrArg (fun z => Sum.inl (l,z)) (f.early p q _ _ _ head (Sum.inl.inj eq))

theorem publish {Z : Type} (op oq : ℕ → Z) (p q : P) (s t : fmt.Packet) (l : List Tape)
    (head : pool (fmt.stage s) = pool (fmt.stage t))
    (eq : presented f op p l = presented f oq q l)
    (last : ∀ past : List Tape, op past.length = oq past.length →
      fmt.guide.view s past = fmt.guide.view t past) :
    (printer v a b fmt width height).data (u.put (fmt.stage s) p) s l =
      (printer v a b fmt width height).data (u.put (fmt.stage t) q) t l := by
  let middle := l.drop xs.length
  let tail := middle.drop (HayateGkr.calls j n).length
  unfold presented at eq
  dsimp only at eq
  simp only [printer,HayateLabels.step]
  by_cases early : l.length < xs.length
  · erw [ite_eq_left early,ite_eq_left early] at eq ⊢
    exact congrArg (fun z => Sum.inl (l,z)) (f.early p q _ _ _ head (Sum.inl.inj eq))
  erw [ite_eq_right early,ite_eq_right early,Sum.inr.injEq] at eq
  erw [ite_eq_right early,ite_eq_right early]
  by_cases gkr : middle.length < (HayateGkr.calls j n).length
  · erw [ite_eq_left gkr,ite_eq_left gkr] at eq ⊢
    exact congrArg (fun z => Sum.inr (Sum.inl (middle,z)))
      (lookup width height p q _ _ _ head (Sum.inl.inj eq) f)
  erw [ite_eq_right gkr,ite_eq_right gkr,Sum.inr.injEq] at eq
  erw [ite_eq_right gkr,ite_eq_right gkr]
  by_cases late : tail.length < ys.length
  · erw [ite_eq_left late,ite_eq_left late] at eq ⊢
    exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inl (tail,z))))
      (f.late p q _ _ _ _ _ _ _ head (Sum.inl.inj eq))
  erw [ite_eq_right late,ite_eq_right late,Sum.inr.injEq] at eq
  erw [ite_eq_right late,ite_eq_right late]
  exact congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (tail.drop ys.length,z)))) (last _ eq)

end
end FormalProof4FHE.HasteBoots.HayateSubmissions
