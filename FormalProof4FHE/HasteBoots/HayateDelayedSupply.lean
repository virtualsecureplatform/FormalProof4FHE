module
public import FormalProof4FHE.HasteBoots.HayateDelayed
public import FormalProof4FHE.HasteBoots.HayateAnnouncements
public import FormalProof4FHE.HasteBoots.HayateParcel

@[expose] public section
/-!
# Early probes for the two direct roles

The row matrix is obtained from the initial witness and setup
digests. The prefix projection uses only the candidate pool of
this matrix. The ordinary verifier still authenticates every
individual table including the borrow tables.
-/
namespace FormalProof4FHE.HasteBoots.HayateDelayedSupply

open HayateInitial (Source)
open HayateDatabase (Probe)
open HayateInstructions (words)
open HayateAuthenticated (Main Key)
open HayateDelayed (Plan rotation switching)
open HayateAnnouncements (Header header)
open HayateRebase (pool)
open HayateBundles (Matrix)
open HayateReadout (Rotation Switch ext)
open HayateDeclarations (depths)
open HayateTerminal (first second)
open WhirMultiProof (Cache Collision)
open WhirCacheAgreement (Extends)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

variable {prof : Protocol16BlowupProfile} {r k b : ℕ} {lift : Bool} (plan : Plan)

def visible (h : Header) : Header := ⟨h.1, plan.cover h.2⟩

def initial (s : Source lift b r) (db : Cache) : Matrix (2^b) r :=
  let a := plan.cover s.layout
  fun i => Plan.rebuild a db (plan.predict a db) b (i.cast s.size.symm)

theorem transport {n : ℕ} (a c : HayateTables.Layout n) (ha : a.size = r) (hc : c.size = r)
    (same : a = c) (db : Cache) (i : Fin r) :
    Plan.rebuild a db (plan.predict a db) b (i.cast ha.symm) =
    Plan.rebuild c db (plan.predict c db) b (i.cast hc.symm) := by
  subst c
  rfl

theorem fixed (s t : Source lift b r) (e : visible plan (header s) = visible plan (header t)) :
    initial plan s = initial plan t := by
  rcases s with ⟨_,_,a,_,ha,_⟩
  rcases t with ⟨_,_,c,_,hc,_⟩
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  funext db i
  exact (congrFun (HayatePublicLayout.predict a plan db b) (i.cast ha.symm)).symm.trans
    ((transport plan (plan.cover (HayatePublicLayout.shape a))
      (plan.cover (HayatePublicLayout.shape c)) ha hc (eq_of_heq h) db i).trans
      (congrFun (HayatePublicLayout.predict c plan db b) _))

variable (m : Main prof r) (w : Key prof k) (size : r ≤ 138*1024+192) (small : k ≤ 1024)

def main : Probe (HayateStagePrefix.main prof r).Packet words :=
  (((rotation.rows (rotation.cover m.source.layout) m.source.size _ (depths prof).1).pair
    ((ext m.inner m.tail.first.tree.root 1 _ 4 (depths prof).2.2.1).pair
      ((ext m.inner m.tail.second.tree.root 2 _ 4 (depths prof).2.2.2.1).pair
        (ext m.inner m.tail.third.tree.root 3 _ 4 (depths prof).2.2.2.2.1)))).weaken
    (le_trans (Nat.le_add_right _ _) (HayateFill.capacity m w size small))).map
      (HayateFill.rotation m)

def key : Probe (HayateStagePrefix.key prof small).Packet words :=
  (((switching.rows (switching.cover w.source.layout) w.source.size _ (depths prof).2.1).pair
    ((ext w.source.layout.ctx w.tail.first.tree.root 1 _ 3 (depths prof).2.2.2.2.2.1).pair
      (ext w.source.layout.ctx w.tail.second.tree.root 2 _ 2 (depths prof).2.2.2.2.2.2))).weaken
    (le_trans (Nat.le_add_left _ _) (HayateFill.capacity m w size small))).map
      (HayateFill.switching w small)

variable {old final : Cache} (le : Extends old final) (free : ¬ Collision final)
include le free in
theorem restore_main (joint : rotation.joined m.blocks.desc) (l : List HayateProfiles.Tape)
    (pass : m.check.verify old l) :
    (main m w size small).read final = (HayateFill.main m w size small).read final := by
  obtain ⟨ix,ok⟩ := HayateFrontCheck.main m old l pass
  apply congrArg (HayateFill.rotation m)
  refine Prod.ext ?_ rfl
  funext i
  exact congrFun (rotation.restore m.blocks joint le free ok) _

include le free in
theorem restore_key (joint : switching.joined w.blocks.desc) (l : List HayateProfiles.Tape)
    (pass : (w.check small).verify old l) :
    (key m w size small).read final = (HayateFill.key m w size small).read final := by
  obtain ⟨ix,ok⟩ := HayateFrontCheck.key w small old l pass
  apply congrArg (HayateFill.switching w small)
  refine Prod.ext ?_ rfl
  funext i
  exact congrFun (switching.restore w.blocks joint le free ok) _


theorem main_pool (m' : Main prof r) (w' : Key prof k)
    (eq : visible rotation (header m.source) = visible rotation (header m'.source)) (db : Cache) :
    pool ((HayateStagePrefix.main prof r).stage ((main m w size small).read db)) =
    pool ((HayateStagePrefix.main prof r).stage ((main m' w' size small).read db)) := by
  change HayateRebase.pool
    (HayateStage.main prof (initial rotation m.source db) m.batch m.replies m.y _) =
    HayateRebase.pool
      (HayateStage.main prof (initial rotation m'.source db) m'.batch m'.replies m'.y _)
  simp only [pool,HayateStage.main,fixed _ _ _ eq]

theorem key_pool (m' : Main prof r) (w' : Key prof k)
    (eq : visible switching (header w.source) = visible switching (header w'.source)) (db : Cache) :
    pool ((HayateStagePrefix.key prof small).stage ((key m w size small).read db)) =
    pool ((HayateStagePrefix.key prof small).stage ((key m' w' size small).read db)) := by
  change HayateRebase.pool
    (HayateStage.key prof small (initial switching w.source db) w.batch w.y _) =
    HayateRebase.pool
      (HayateStage.key prof small (initial switching w'.source db) w'.batch w'.y _)
  simp only [pool,HayateStage.key,fixed _ _ _ eq]

end
end FormalProof4FHE.HasteBoots.HayateDelayedSupply
