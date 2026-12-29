module
public import FormalProof4FHE.HasteBoots.HayateReplayPaths

@[expose] public section
/-!
# Composing implications between runs of the compact verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateReverify

open HayateProfiles (Tape)
open HayateScript (Script)
open HayateVerification (Check)
open HayateStage (Stage)
open HayateReplayPaths (Replays)
open HayateMultiproof (Opening)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

variable {A : Type} {bs cs : List Bool} {old final : Cache} {L L' : Cache → Prop}
    {s t : Script Prop bs}

def Keeps (old final : Cache) (u : Check s L) (v : Check t L') :=
  ∀ l, u.verify old l → v.verify final l

theorem point {n d r : ℕ} {a b : HayateBundles.Code n d} {u v : HayateBundles.Matrix n r}
    {size : d ≤ 18} (l : List Tape) :
    (HayateRowScript.point a u size).run l = (HayateRowScript.point b v size).run l := by
  rw [HayateDraws.point,HayateDraws.point]

theorem wide {a b : HayateChecks.Test} (l : List Tape) :
    (Script.wide a).run l = (Script.wide b).run l := by
  rw [HayateDraws.wide,HayateDraws.wide]

theorem step {x y : Script A bs} {f g : A → Script Prop cs}
    {u : ∀ z, Check (f z) L} {v : ∀ z, Check (g z) L'}
    (eq : ∀ l, x.run l = y.run l) (h : ∀ z, Keeps old final (u z) (v z)) :
    Keeps old final (Check.bind x u) (Check.bind y v) := by
  intro l ok
  change (u (x.run l)).verify old (l.drop bs.length) at ok
  rw [eq] at ok
  exact h _ _ ok

theorem both {cond : Prop} {u : Check s L} {v : Check t L'}
    (h : Keeps old final u v) :
    Keeps old final (Check.and cond u) (Check.and cond v) :=
  fun l z => ⟨z.1,h l z.2⟩

theorem opened {n : ℕ} {p q : HayateWhirScript.Proof n bs}
    {u : Opening p} {v : Opening q} {c : HayateSumcheck.Claim}
    (h : Replays old final u v) :
    Keeps old final (Check.opening u c) (Check.opening v c) := h c

variable {r n d : ℕ} (p : Stage d r bs) (a : HayateBundles.Code n d)
    (ys : HayateBundles.Matrix n r) (o : HayateOpeningScript.Opening a ys bs)

/-- Replace the word and the opening proof, keeping the entire batch. -/
def replace : Stage d r bs :=
  ⟨n,a,ys,p.stages,p.terms,p.queries,p.width,p.batch,o⟩

theorem stage (u : ∀ w z, Check (p.opening.program w z) L)
    (v : ∀ w z, Check (o.program w z) L') (h : ∀ w z, Keeps old final (u w z) (v w z)) :
    Keeps old final (Check.stage p u) (Check.stage (replace p a ys o) v) := by
  unfold Check.stage
  apply step
  · intro l
    exact (HayateDraws.batch p.batch p.code p.ys l).trans (HayateDraws.batch p.batch a ys l).symm
  exact fun _ => both (h _ _)

end
end FormalProof4FHE.HasteBoots.HayateReverify
