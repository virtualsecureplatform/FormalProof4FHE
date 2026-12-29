module
public import FormalProof4FHE.HasteBoots.HayateRustOrderRead
public import FormalProof4FHE.HasteBoots.HayateRustInstanceRead
public import FormalProof4FHE.HasteBoots.HayateStatementMatch

@[expose] public section
/-!
# Public layout at the page being read

The direct proof registers the borrows after the first challenges.
The early header still determines every commitment the reader uses.
The WHIR context is present only after the instance has been sent.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustStation

open HayateReadRows (Plan)
open HayateParentBytes (Primary Secondary direct)
open HayateParentRoots (mainRoots keyRoots)
open HayateStatementReader (mainHeader keyHeader)
open HayateRustOuter (reading outer instanceAt)
open HayateNativeReader (header)
open HayatePublicMessages (publicHeader stamp pending)
open HayateHistory (Page)
open HayateLocations (Version count keyCount)
open HayateSetupBytes (Roots)
open HayateGeometry (Rotation Switching tables)
open NativeRootMessage (Digest)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open scoped Classical
noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {v : Version} {k r : ℕ} {p : Plan (count v k)} {q : Plan (keyCount k)}
    {x : Primary v k} {y : Secondary v k} {z : Page} {b : Bool}
    {prof : Protocol16BlowupProfile}
def mainNow (p : Plan (count v k)) (x : Primary v k) (d : Roots 2) (z : Page) :=
  mainHeader x d (reading p true z).layout.ctx

def keyNow (q : Plan (keyCount k)) (y : Secondary v k) (d : Roots 12) (z : Page) :=
  keyHeader y d (reading q false z).layout.ctx

theorem rotation_plan {d : Roots 2} (geometry : Rotation v k p) (cap : p.layout.cap = 8)
    (listed : List.ofFn (mainRoots x d) = List.ofFn p.layout.commit) (small : k ≤ 1024) :
    HayateGeometryPlans.rotation v k small (mainNow p x d z).header = reading p true z := by
  rcases p with ⟨n,⟨lift,ctx,rows,roots,width,single⟩,size,fit⟩
  rcases geometry with ⟨rfl,rfl,entries⟩
  change width = 8 at cap
  subst width
  have hs : rows = fun i => HayateGeometry.height v k i.val := funext entries
  subst rows
  have eq : mainRoots x d = roots := List.ofFn_injective listed
  subst roots
  by_cases hit : instanceAt z true = none
  · rw [mainNow,reading,ite_eq_left hit]
    rfl
  rw [mainNow,reading,ite_eq_right hit]
  rfl

theorem key_plan {d : Roots 12} (geometry : Switching k q) (cap : q.layout.cap = 1)
    (listed : List.ofFn (keyRoots y d) = List.ofFn q.layout.commit) (small : k ≤ 1024) :
    HayateGeometryPlans.switching k small (keyNow q y d z).header = reading q false z := by
  rcases q with ⟨n,⟨lift,ctx,rows,roots,width,single⟩,size,fit⟩
  rcases geometry with ⟨rfl,rfl⟩
  change width = 1 at cap
  subst width
  have hs : rows = fun _ => 1 := funext (single rfl)
  subst rows
  have eq : keyRoots y d = roots := List.ofFn_injective listed
  subst roots
  by_cases hit : instanceAt z false = none
  · rw [keyNow,reading,ite_eq_left hit]
    rfl
  rw [keyNow,reading,ite_eq_right hit]
  rfl

theorem shape (a : Plan r) : header (reading a b z) = header a := by
  unfold reading
  split <;> rfl

theorem observed (p : Plan r) (hit : instanceAt z b ≠ none) :
    (reading p b z).layout.ctx = p.layout.ctx := by
  rw [reading,ite_eq_right hit]
theorem delay_iff : (k = 1 ∧ count v k = 162) ↔ direct v k := by
  cases v <;> simp [direct, count, HayateLocations.perGate]
  omega

theorem stamp_read {bs : List Bool} {d : ℕ}
    {fmt : HayateStagePrefix.Format d r bs} (s : HayatePublicMessages.Contents fmt)
    {early : Prop} {a : s.Source} {now : HayateAnnouncements.Header}
    (joint : s.delay = true → s.joint a)
    (late : ¬ (early ∧ s.delay = true) → now = s.initial a)
    (seen : early ∧ s.delay = true →
      HayateDelayedSupply.visible s.plan now = HayateDelayedSupply.visible s.plan (s.initial a)) :
    publicHeader s early now = stamp s early a := by
  unfold publicHeader stamp pending
  by_cases hit : early ∧ s.delay = true
  · rw [ite_eq_left hit,ite_eq_left ⟨hit.1,hit.2,joint hit.2⟩,seen hit]
  rw [ite_eq_right hit,ite_eq_right (fun h => hit ⟨h.1,h.2.1⟩),late hit]
variable {size : count v k ≤ 138*1024+192} {small : k ≤ 1024}
    {main : HayateAuthenticated.Main prof (count v k)} {key : HayateAuthenticated.Key prof k}
    {early : Prop}

structure MainLayout (p : Plan (count v k)) (x : Primary v k) (d : Roots 2)
    (main : HayateAuthenticated.Main prof (count v k)) : Prop where
  geometry : Rotation v k p
  cap : p.layout.cap = 8
  listed : List.ofFn (mainRoots x d) = List.ofFn p.layout.commit
  initial : header p = HayateAnnouncements.header main.source
  joint : direct v k → HayateDelayed.rotation.joined main.blocks.desc

structure KeyLayout (v : Version) (q : Plan (keyCount k)) (y : Secondary v k) (d : Roots 12)
    (key : HayateAuthenticated.Key prof k) : Prop where
  geometry : Switching k q
  cap : q.layout.cap = 1
  listed : List.ofFn (keyRoots y d) = List.ofFn q.layout.commit
  initial : header q = HayateAnnouncements.header key.source
  joint : direct v k → HayateDelayed.switching.joined key.blocks.desc

theorem delay {d : Bool} (value : d = decide (k = 1 ∧ count v k = 162)) :
    d = true ↔ direct v k := by rw [value,decide_eq_true_iff,delay_iff]
theorem MainLayout.stamped {d d' : Roots 2} (h : MainLayout p x d main)
    (size : count v k ≤ 138*1024+192) (small : k ≤ 1024)
    (available : ¬ (early ∧ direct v k) → d' = d) :
    let s := HayatePublicMessages.main prof size small
    publicHeader s early (header (HayateGeometryPlans.rotation v k small (mainNow p x d' z).header)) =
      stamp s early (main,key) := by
  let s := HayatePublicMessages.main prof size small
  have when : s.delay = true ↔ direct v k := delay rfl
  have eq := (rotation_plan (z := z) h.geometry h.cap h.listed small)
  have whole := (congrArg header eq).trans ((shape p).trans h.initial)
  apply stamp_read s
  · exact fun hit => h.joint (when.mp hit)
  · intro late
    rw [available (fun seen => late ⟨seen.1,when.mpr seen.2⟩)]
    exact whole
  intro seen
  have solo := when.mp seen.2
  change HayateDelayedSupply.visible HayateDelayed.rotation _ =
    HayateDelayedSupply.visible HayateDelayed.rotation (HayateAnnouncements.header main.source)
  rw [← whole]
  obtain ⟨rfl,rfl⟩ := solo
  exact HayateStatementMatch.main_early x d' d _ _
theorem KeyLayout.stamped {d d' : Roots 12} (h : KeyLayout v q y d key)
    (size : count v k ≤ 138*1024+192) (small : k ≤ 1024)
    (available : ¬ (early ∧ direct v k) → d' = d) :
    let s := HayatePublicMessages.key prof size small
    publicHeader s early (header (HayateGeometryPlans.switching k small (keyNow q y d' z).header)) =
      stamp s early (main,key) := by
  let s := HayatePublicMessages.key prof size small
  have when : s.delay = true ↔ direct v k := delay rfl
  have eq := (key_plan (z := z) h.geometry h.cap h.listed small)
  have whole := (congrArg header eq).trans ((shape q).trans h.initial)
  apply stamp_read s
  · exact fun hit => h.joint (when.mp hit)
  · intro late
    rw [available (fun seen => late ⟨seen.1,when.mpr seen.2⟩)]
    exact whole
  intro seen
  have solo := when.mp seen.2
  change HayateDelayedSupply.visible HayateDelayed.switching _ =
    HayateDelayedSupply.visible HayateDelayed.switching (HayateAnnouncements.header key.source)
  rw [← whole]
  obtain ⟨rfl,rfl⟩ := solo
  exact HayateStatementMatch.key_early y d' d _ _
end
end FormalProof4FHE.HasteBoots.HayateRustStation
