module
public import FormalProof4FHE.HasteBoots.WhirProbeCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainProbe
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirJointQueries (Log)
open WhirMultiProof (Cache extWord)
open WhirFoldTransfer (Attempt)
open WhirMainInner (Readers schedule)
open WhirStageReader (Spec)
open WhirMainConfigured (loc0 loc1 loc2 loc3)
open WhirMainTickets (seedInput)
open WhirMainCache (pointAt)
open WhirRootReader (digest)
open WhirProbeCache (Local Matches)
open WhirOodBinding (attempt)
noncomputable section

variable {S R : Type} {q g p r : ℕ} (step : S → OracleMachine.Command S R)
    (ctx pr : Digest) (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r)

def cfg (old : Cache) :=
  WhirMainReconstruct.readers step ctx pr grind base spec (WhirMainRaw.full old)

def wrap (h : Log (S ⊕ R)) : Log (S ⊕ R) := (h.1,.start [] :: h.2)
def blank : Cache := fun _ => none

open WhirDynamicPlan (Block count requests slot)
open WhirNonceLocator (Locator)
open WhirPriorScalars (View)
open WhirOodBinding (Root)
open WhirMainRouting (readers)

def atPoint {N : ℕ} (pr : Digest) (round k : ℕ) (z : Locator N) (xs : Input) :=
  xs.take (WhirSchedule.position pr round k (z.offset (z.locate xs)))

theorem point {b k d n N : ℕ} (c : WhirMainFold.Edge S R q b k d n g)
    (round : ℕ) (z : Locator N) (p : Block b k) (dst : Input → View (count N p) → Root d)
    (i : Fin (q+1)) (h : Log (S ⊕ R)) :
    ((readers step c round z p dst).pick i h).pre =
      atPoint c.profile round k z (seedInput step c.profile n h) := by
  simp only [readers,WhirMainTickets.pick,WhirMainTickets.build,WhirDynamicPlan.point]
  rfl


def firstKey (h : Log (S ⊕ R)) :=
  atPoint pr 0 1 (loc0 pr spec) (seedInput step pr 106 (wrap h))

def first (old : Cache) (i : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let c := (cfg step ctx pr grind base spec old).first
  attempt c.dst (c.pick i h)

theorem first_local :
    Local q (fun (_ : Fin 1) h => digest (firstKey step pr spec h))
      (fun _ => 15) (first step ctx pr grind base spec) := by
  intro old final i h same
  let c := (schedule pr grind base).first
  let p := WhirMainInitial.block pr spec
  let dst : Input → View (count 1 p) → Root 17 := WhirMainConfigured.dst1 ctx pr grind base
    (WhirMainReconstruct.seed pr spec (WhirMainRaw.full blank))
  let f := fun word => (schedule pr grind base).second.src word
  let t := (readers step c 0 (loc0 pr spec) p dst).pick i h
  have eq : extWord ctx 1 old (digest t.pre) 15 4 = extWord ctx 1 final (digest t.pre) 15 4 := by
    unfold t
    rw [point step c 0 (loc0 pr spec) p dst i h]
    exact same 0 ctx 1 4 (by decide)
  let target := fun word => (⟨t.seed,t.nonce,t.word,t.alpha,WhirBooleanRows.decode 17
    (WhirOodBinding.select 17 (f word).book t.z t.y).coeff⟩ : Attempt 19 1)
  exact congrArg target eq

open WhirMainCache (withWord)

variable {B K D n m j N width : ℕ}
    (c : WhirMainFold.Edge S R q B K D n g) (z : Locator N) (prev : Locator j)
    (round fold : ℕ) (p0 : WhirDynamicPlan.Block B K)
    (src : (Fin (2^m) → WhirCosetFold.Block WhirGoldFour.K width) → Root D)

def route (old : Cache) (i : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let p := withWord ctx c.profile prev (D+K) fold round (fun _ => old) p0
  let dst := fun (x : Input) (_ : View (count N p)) =>
    src (extWord ctx (round+2) old (digest x) m width)
  attempt dst ((readers step c (round+1) z p dst).pick i h)

def keys (idx : Fin 2) (h : Log (S ⊕ R)) :=
  let input := seedInput step c.profile n (wrap h)
  let xs := atPoint c.profile (round+1) K z input
  let off := z.offset (z.locate input)
  if idx = 0 then digest (pointAt c.profile prev fold round (xs.take off))
  else digest xs

theorem route_local (hk : K ≤ 4) (hw : width ≤ 4) :
    Local q (keys step c z prev round fold)
      (fun j => if j = 0 then B else m) (route step ctx c z prev round fold p0 src) := by
  intro old final i h same
  let dst : Input → View (count N p0) → Root D := fun _ _ => src 0
  let t := (readers step c (round+1) z p0 dst).pick i h
  let off := z.offset (z.locate (seedInput step c.profile n h))
  let before := digest (pointAt c.profile prev fold round (t.pre.take off))
  have s : extWord ctx (round+1) old before B K = extWord ctx (round+1) final before B K := by
    unfold before t
    rw [point step c (round+1) z p0 dst i h]
    exact same 0 ctx _ _ hk
  have dest : extWord ctx (round+2) old (digest t.pre) m width =
      extWord ctx (round+2) final (digest t.pre) m width := by
    unfold t
    rw [point step c (round+1) z p0 dst i h]
    exact same 1 ctx _ _ hw
  let build := fun word next => (⟨t.seed,t.nonce,word,t.alpha,WhirBooleanRows.decode D
    (WhirOodBinding.select D (src next).book t.z t.y).coeff⟩ : Attempt B K)
  exact congrArg₂ build s dest

variable (terminal : WhirOodBinding.Config 12 3 6 39 g) (data : Block 12 3)

def lastKey (h : Log (S ⊕ R)) :=
  let xs := seedInput step terminal.profile 39 (wrap h)
  let off := z.offset (z.locate xs)
  let whole := xs.take (WhirSchedule.finish terminal.profile 3 3 0 off)
  pointAt terminal.profile prev 4 2 (whole.take off)

def ending (old : Cache) : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3 :=
  WhirMainRouting.lastPick step z terminal
    (withWord ctx terminal.profile prev 9 4 2 (fun _ => old) data)

theorem end_local :
    Local q (fun (_ : Fin 1) h => digest (lastKey step z prev terminal h))
      (fun _ => 12) (ending step ctx z prev terminal data) := by
  intro old final i h same
  have eq := same 0 ctx 3 3 (by decide)
  let a := WhirMainRouting.lastPick step z terminal data i h
  let build := fun word => (⟨a.seed,a.nonce,word,a.alpha,a.target⟩ : Attempt 12 3)
  exact congrArg build eq


def planOf {b k : ℕ} (p : Block b k) := (⟨p.r,p.prior⟩ : Σ r, Fin r → WhirPriorScalars.Request)

theorem route_eq (p1 : Block B K) (eq : planOf p0 = planOf p1) (old : Cache) :
    route step ctx c z prev round fold p0 src old =
      route step ctx c z prev round fold p1 src old := by
  cases p0
  cases p1
  unfold planOf at eq
  cases eq
  rfl

theorem end_eq (p1 : Block 12 3) (eq : planOf data = planOf p1) (old : Cache) :
    ending (q := q) step ctx z prev terminal data old =
      ending step ctx z prev terminal p1 old := by
  cases data
  cases p1
  unfold planOf at eq
  cases eq
  rfl

def second (old : Cache) (i : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let a := (cfg step ctx pr grind base spec old).second
  attempt a.dst (a.pick i h)

def third (old : Cache) (i : Fin (q+1)) (h : Log (S ⊕ R)) :=
  let a := (cfg step ctx pr grind base spec old).third
  attempt a.dst (a.pick i h)

def last (old : Cache) := (cfg step ctx pr grind base spec old).pick


theorem second_plan (old final : Cache) :
    planOf (WhirMainReconstruct.second step ctx pr grind base spec (WhirMainRaw.full old)).second =
    planOf (WhirMainReconstruct.second step ctx pr grind base spec (WhirMainRaw.full final)).second := by
  simp only [planOf,WhirMainReconstruct.second,WhirMainCarry.block,WhirMainCarry.plan,WhirMainCarry.pos,
    WhirMainReconstruct.config,WhirMainConfigured.configured,WhirMainInitial.install,
    WhirMainRouting.readers,schedule]

theorem third_plan (old final : Cache) :
    planOf (WhirMainReconstruct.thirdInput step ctx pr grind base spec (WhirMainRaw.full old)).third =
    planOf (WhirMainReconstruct.thirdInput step ctx pr grind base spec (WhirMainRaw.full final)).third := by
  simp only [planOf,WhirMainReconstruct.thirdInput,WhirMainReconstruct.second,WhirMainCarry.block,WhirMainCarry.plan,WhirMainCarry.pos,
    WhirMainReconstruct.config,WhirMainConfigured.configured,WhirMainInitial.install,
    WhirMainRouting.readers,schedule,WhirMainCache.inputs,WhirMainCache.withWord,WhirDynamicPlan.requests,
    WhirDynamicPlan.count]

theorem last_plan (old final : Cache) :
    planOf (WhirMainReconstruct.build step ctx pr grind base spec (WhirMainRaw.full old)).last =
    planOf (WhirMainReconstruct.build step ctx pr grind base spec (WhirMainRaw.full final)).last := by
  simp only [planOf,WhirMainReconstruct.build,WhirMainChecks.third,WhirMainReconstruct.thirdInput,
    WhirMainReconstruct.second,WhirMainCarry.block,WhirMainCarry.plan,WhirMainCarry.pos,
    WhirMainReconstruct.config,WhirMainConfigured.configured,WhirMainInitial.install,
    WhirMainRouting.readers,schedule,WhirMainCache.inputs,WhirMainCache.withWord,WhirDynamicPlan.requests,
    WhirDynamicPlan.count]

theorem second_local :
    Local q (keys step (schedule pr grind base).second (loc1 pr spec) (loc0 pr spec) 0 1)
      (fun j => if j = 0 then 15 else 13) (second step ctx pr grind base spec) := by
  let a := WhirMainReconstruct.second step ctx pr grind base spec (WhirMainRaw.full blank)
  have good := route_local step ctx (schedule pr grind base).second (loc1 pr spec) (loc0 pr spec)
    0 1 a.second (WhirMainChecks.third pr grind base).src (by decide) (by decide)
  have same : second step ctx pr grind base spec =
      route step ctx (schedule pr grind base).second (loc1 pr spec) (loc0 pr spec) 0 1 a.second (WhirMainChecks.third pr grind base).src := by
    funext old
    let other := WhirMainReconstruct.second step ctx pr grind base spec (WhirMainRaw.full old)
    exact (route_eq step ctx (schedule pr grind base).second (loc1 pr spec) (loc0 pr spec) 0 1 a.second (WhirMainChecks.third pr grind base).src other.second
      (second_plan step ctx pr grind base spec blank old) old).symm
  rw [same]
  exact good

theorem third_local :
    Local q (keys step (WhirMainChecks.third pr grind base) (loc2 pr spec) (loc1 pr spec) 1 4)
      (fun j => if j = 0 then 13 else 12) (third step ctx pr grind base spec) := by
  let a := WhirMainReconstruct.thirdInput step ctx pr grind base spec (WhirMainRaw.full blank)
  have good := route_local step ctx (WhirMainChecks.third pr grind base) (loc2 pr spec) (loc1 pr spec)
    1 4 a.third (schedule pr grind base).last.src (by decide) (by decide)
  have same : third step ctx pr grind base spec =
      route step ctx (WhirMainChecks.third pr grind base) (loc2 pr spec) (loc1 pr spec) 1 4 a.third (schedule pr grind base).last.src := by
    funext old
    let other := WhirMainReconstruct.thirdInput step ctx pr grind base spec (WhirMainRaw.full old)
    exact (route_eq step ctx (WhirMainChecks.third pr grind base) (loc2 pr spec) (loc1 pr spec) 1 4 a.third (schedule pr grind base).last.src other.third
      (third_plan step ctx pr grind base spec blank old) old).symm
  rw [same]
  exact good

theorem last_local :
    Local q (fun (_ : Fin 1) h =>
      digest (lastKey step (loc3 pr spec) (loc2 pr spec) (schedule pr grind base).last h))
      (fun _ => 12) (last step ctx pr grind base spec) := by
  let a := WhirMainReconstruct.build step ctx pr grind base spec (WhirMainRaw.full blank)
  have good := end_local (q := q) step ctx (loc3 pr spec) (loc2 pr spec) (schedule pr grind base).last a.last
  have same : last step ctx pr grind base spec =
      ending (q := q) step ctx (loc3 pr spec) (loc2 pr spec) (schedule pr grind base).last a.last := by
    funext old
    let other := WhirMainReconstruct.build step ctx pr grind base spec (WhirMainRaw.full old)
    exact (end_eq (q := q) step ctx (loc3 pr spec) (loc2 pr spec) (schedule pr grind base).last a.last other.last
      (last_plan step ctx pr grind base spec blank old) old).symm
  rw [same]
  exact good

end
end FormalProof4FHE.HasteBoots.WhirMainProbe
