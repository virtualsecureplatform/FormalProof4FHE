module
public import FormalProof4FHE.HasteBoots.HayateDelayedSupply

@[expose] public section
/-!
# From decoded public messages to a binding policy

A decoder returns a layout and the public messages at the current
slot. It has no argument for the database. Even a partial decoder
suffices. Before the direct roles announce borrow digests, the
comparison uses the witness tree and deterministic slot order.
The sum tag distinguishes a full header from this projection.
-/
namespace FormalProof4FHE.HasteBoots.HayatePublicMessages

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

open HayateSubmissions (Fields presented)
open HayateAuthenticated (Main Key)
open HayateAnnouncements (Header Body Lift Plain header first second)

variable {P X Y : Type} {d r g j n k : ℕ} {bs xs ys : List Bool}
    {goal : Claim k → Prop} {v : P → Role r d g j n bs X Y xs ys}
    {h : Reading v goal} {cert : Certificate h}
    {u : Update cert} {a : Early v} {b : Late v}

structure Contents (fmt : Format d r bs) where
  Source : Type
  Data : Type
  wrap : Source → Parcel fmt
  initial : Source → Header
  opening : Source → ℕ → Data
  delay : Bool
  plan : HayateDelayed.Plan
  joint : Source → Prop
  preview : Source → HayateDatabase.Probe fmt.Packet HayateInstructions.words
  early : ∀ x y, HayateDelayedSupply.visible plan (initial x) =
    HayateDelayedSupply.visible plan (initial y) → ∀ db,
    pool (fmt.stage ((preview x).read db)) = pool (fmt.stage ((preview y).read db))
  restore : ∀ x, joint x → ∀ {old final}, WhirCacheAgreement.Extends old final →
    ¬ WhirMultiProof.Collision final → ∀ l, (wrap x).sent.check.verify old l →
      (preview x).read final = (wrap x).supply.read final
  same : ∀ x y, initial x = initial y → ∀ db,
    pool (fmt.stage ((wrap x).supply.read db)) = pool (fmt.stage ((wrap y).supply.read db))
  enough : ∀ x y, initial x = initial y → ∀ db past, opening x past.length = opening y past.length →
    fmt.guide.view ((wrap x).supply.read db) past = fmt.guide.view ((wrap y).supply.read db) past

variable {fmt : Format d r bs} (s : Contents fmt) (f : Fields u a b)

abbrev Public :=
  (Header ⊕ Header) × (f.Intro ⊕ ((Fin (j+1) → HayateGrand.Job (Tuple r) (n+1)) ×
    Option (HayateProductTree.Path (j+1) n)) ⊕ f.Final ⊕ s.Data)

/-- A page carries the full header after the early phase.
    The tag is computed by the reader, with no additional wire byte. -/
def publicHeader (early : Prop) (h : Header) : Header ⊕ Header :=
  if early ∧ s.delay = true then .inr (HayateDelayedSupply.visible s.plan h) else .inl h

def pending (early : Prop) (x : s.Source) := early ∧ s.delay = true ∧ s.joint x

def stamp (early : Prop) (x : s.Source) : Header ⊕ Header :=
  if pending s early x then .inr (HayateDelayedSupply.visible s.plan (s.initial x))
  else .inl (s.initial x)

def supply (early : Prop) (x : s.Source) : HayateDatabase.Probe fmt.Packet HayateInstructions.words :=
  if pending s early x then s.preview x else (s.wrap x).supply

theorem full {early : Prop} (after : ¬ early) (h : Header) (x : s.Source)
    (ok : publicHeader s early h = stamp s early x) : h = s.initial x := by
  simpa only [publicHeader,stamp,pending,after,false_and,ite_false,Sum.inl.injEq] using ok

theorem precommitted {early : Prop} (before : early) (use : s.delay = true)
    (h : Header) (x : s.Source) :
    publicHeader s early h = stamp s early x ↔ s.joint x ∧
      HayateDelayedSupply.visible s.plan h = HayateDelayedSupply.visible s.plan (s.initial x) := by
  by_cases good : s.joint x <;> simp [publicHeader,stamp,pending,before,use,good]

def sent (x : s.Source) (p : P) (past : List Tape) : Public s f :=
  (stamp s (past.length < xs.length) x,presented f (s.opening x) p past)

variable (width : j+1 ≤ 18) (height : n+1 ≤ 31)

def scheme (u : Update cert) (a : Early v) (b : Late v) (fmt : Format d r bs)
    (width : j+1 ≤ 18) (height : n+1 ≤ 31) :
    Schema cert (HayateRolePrefix.linked v a b (HayateVisible.opening fmt) width height) fmt :=
  ⟨u,printer v a b fmt width height⟩

abbrev Decoder := Index v → Page → List Tape → Option (Public s f)

def label (x : s.Source) (p : P) (past : List Tape) :=
  (supply s (past.length < xs.length) x).map fun w =>
    some ((printer v a b fmt width height).data (u.put (fmt.stage w) p) w past)

theorem bound (x y : s.Source) (p q : P) (past : List Tape)
    (e : sent s f x p past = sent s f y q past) (db : Cache) :
    (label (u := u) (a := a) (b := b) s width height x p past).read db =
      (label (u := u) (a := a) (b := b) s width height y q past).read db := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  unfold stamp at h₁
  unfold label supply
  split at h₁ <;> split at h₁
  · next hx hy =>
    rw [ite_eq_left hx,ite_eq_left hy]
    exact congrArg some (HayateSubmissions.publish_early f fmt width height _ _ p q _ _ past
      hx.1 (s.early _ _ (Sum.inr.inj h₁) db) h₂)
  · contradiction
  · contradiction
  next hx hy =>
    rw [ite_eq_right hx,ite_eq_right hy]
    have eq := Sum.inl.inj h₁
    exact congrArg some (HayateSubmissions.publish f fmt width height _ _ p q _ _ past
      (s.same _ _ eq db) h₂ (s.enough _ _ eq db))

def policy (decode : Decoder s f) : Policy (scheme u a b fmt width height) where
  announced i z past t p y :=
    ∃ x, t = s.wrap x ∧ decode i z past = some (sent s f x p past) ∧
      y = label (u := u) (a := a) (b := b) s width height x p past
  binding := by
    rintro i z past t p _ w q _ ⟨x,rfl,hx,rfl⟩ ⟨y,rfl,hy,rfl⟩ db
    exact bound s f width height _ _ _ _ _ (Option.some.inj (hx.symm.trans hy)) db
  correct := by
    rintro i z past t p _ ⟨x,rfl,_,rfl⟩ old final le free l ok
    have same : (supply s (past.length < xs.length) x).read final =
        (s.wrap x).supply.read final := by
      unfold supply
      split
      · next h => exact s.restore x h.2.2 le free l ok
      rfl
    exact congrArg (fun w => some ((printer v a b fmt width height).data
      (u.put (fmt.stage w) p) w past)) same

variable (prof : Protocol16BlowupProfile) (size : r ≤ 138*1024+192) (small : k ≤ 1024)

def main : Contents (HayateStagePrefix.main prof r) where
  Source := Main prof r × Key prof k
  Data := Body 18 r (Lift r)
  wrap x := HayateParcel.main x.1 x.2 size small
  initial x := header x.1.source
  opening x := HayateAnnouncements.main x.1
  delay := decide (k = 1 ∧ r = 162)
  plan := HayateDelayed.rotation
  joint x := HayateDelayed.rotation.joined x.1.blocks.desc
  preview x := HayateDelayedSupply.main x.1 x.2 size small
  early x y := HayateDelayedSupply.main_pool x.1 x.2 size small y.1 y.2
  restore x ok _ _ le free := HayateDelayedSupply.restore_main x.1 x.2 size small le free ok
  same x y h db := HayateAnnouncements.main_pool x.1 y.1 h db
  enough x y h db := HayateAnnouncements.main_view x.1 y.1 h db

def key : Contents (HayateStagePrefix.key prof small) where
  Source := Main prof r × Key prof k
  Data := Body 11 (26*k+13) Plain
  wrap x := HayateParcel.key x.1 x.2 size small
  initial x := header x.2.source
  opening x := HayateAnnouncements.key x.2
  delay := decide (k = 1 ∧ r = 162)
  plan := HayateDelayed.switching
  joint x := HayateDelayed.switching.joined x.2.blocks.desc
  preview x := HayateDelayedSupply.key x.1 x.2 size small
  early x y := HayateDelayedSupply.key_pool x.1 x.2 size small y.1 y.2
  restore x ok _ _ le free := HayateDelayedSupply.restore_key x.1 x.2 size small le free ok
  same x y h db := HayateAnnouncements.key_pool small x.2 y.2 h db
  enough x y h db := HayateAnnouncements.key_view small x.2 y.2 h db

end
end FormalProof4FHE.HasteBoots.HayatePublicMessages
