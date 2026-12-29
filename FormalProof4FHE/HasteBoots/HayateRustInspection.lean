module
public import FormalProof4FHE.HasteBoots.HayateRustPairing
public import FormalProof4FHE.HasteBoots.HayateOnlineGuard

@[expose] public section
/-!
# Online inspection on the archive of the source execution

Every role address and every reply comes from the executed command
stream. The public setup is compared at the actual opening index.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInspection

open InputIndexedOracle (Input World)
open HayateRustScript (At)
open HayateRustReader (Collected)
open HayateRustPairing (Decoded prefixMode)
open HayateRustArchive (addresses Split)
open HayateArchive (Book book ids tapes cache State)
open HayateByteDomain (left)
open HayateXofReader (Verifier)
open HayateCalls (tape)
open HayateOpeningIndex (beginAt)
open HayateLookupRequests (Spec)
open HayateStage (mainBill keyBill)
open HayateExecution (bill)
open HayateRole (Role)
open HayateRolePrefix (Early Late)
open HayateCircuit (Claim Reading)
open HayateCertified (Certificate)
open HayateRebase (Update)
open HayateSubmissions (Fields)
open HayateClaimBinding (Binding)
open HayateObserved (Packet)
open HayateOnlineGuard (ready)
open HayateParameterBytes (parameters)
open HayatePublicClaim (normal)
open HayateStatementReader (rotation switching)
open HayateLoggedReader (rotate)
open HayateStatementWords (Key)
open HayatePreprocess (Setup)
open HayateParameterLog (Parameters)
open HayateProfileHeader (header)
open HayatePayload (parent)
open HayateParentBytes (readMain)
open HayateLocations (Version count)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 175000

variable {M k e : ℕ} {prof : Protocol16BlowupProfile}
    {S R : Type} {ver : Version} {machine : Verifier M R} {world : World} {input : R}
    {steps : ℕ} {pk : Key} {db : Cache} {setup : Setup} {ds ds' : List Input} {c : Claim k}
    {m : HayateAuthenticated.Main prof (count ver k)} {t : HayateAuthenticated.Key prof k}
structure Compared (db : Cache) (ver : Version) (small : k ≤ 1024) (setup : Setup)
    (m : HayateAuthenticated.Main prof (count ver k)) (t : HayateAuthenticated.Key prof k)
    (ds : List Input) : Prop where
  keys : HayateKeyMatch.Matches ver setup m t
  inner : m.inner = setup.1.inner
  main : ∀ i p, At db ds i p → ∃ x, readMain ver k small (parent p) = some x ∧
    header prof setup.1.profile <+: parent p ∧ x.1 = setup.1.setup setup.2 ∧
    x.2.1 5 = setup.1.rotationHelper ∧ x.2.1 16 = setup.1.switchingHelper

structure Recorded (db : Cache) (world : World) (r : Book M) (ver : Version)
    (pk : Key) (small : k ≤ 1024) (setup : Setup) (c : Claim k)
    (m : HayateAuthenticated.Main prof (count ver k)) (t : HayateAuthenticated.Key prof k)
    (ds ds' : List Input) : Prop where
  same : cache r = db
  plan : HayateScheduleCheck.scheduled prof (prefixMode ver) k r
  key : c.statement.key = pk
  compared : Compared db ver small setup m t ds
  split : ∀ a b : List Bool, ds.length = a.length → ds'.length = b.length →
    ∀ domain : 34 ≤ M,
      addresses r domain 0 a = ds ∧ addresses r domain a.length b = ds' ∧
      tapes r domain 0 a = ds.map (HayateRustAccess.page world) ∧
      tapes r domain a.length b = ds'.map (HayateRustAccess.page world)

theorem record {small : k ≤ 1024}
    (same : cache (book machine world input steps) = db)
    (paid : HayateScheduleCheck.scheduled prof (prefixMode ver) k (book machine world input steps))
    (key : c.statement.key = pk) (check : Compared db ver small setup m t ds)
    (history : (tape machine world input steps).map (left M) = ds ++ ds') :
    Recorded db world (book machine world input steps) ver pk small setup c m t ds ds' := by
  refine ⟨same,paid,key,check,?_⟩
  intro a b he hs domain
  have s : Split machine world input steps a b ds ds' := ⟨history,he,hs⟩
  exact ⟨(s.ids_eq domain).1,(s.ids_eq domain).2,s.tapes_eq domain⟩

theorem reached_at {P X Y : Type} {r d g j n : ℕ} {bs xs ys : List Bool}
    {v : P → Role r d g j n bs X Y xs ys}
    (rdr : Book M) (domain : 34 ≤ M) (same : cache rdr = db)
    (addr : addresses rdr domain 0 (bill v) = ds)
    {p : HayateHistory.Page} (hit : At db ds (beginAt xs j n ys) p) :
    HayateOpeningPage.reached v rdr domain 0 p := by
  obtain ⟨a,atI,read⟩ := hit
  rw [← addr,addresses,List.getElem?_ofFn,dite_eq_left (HayateOpeningIndex.bound v),
    Option.some.injEq] at atI
  unfold HayateOpeningPage.reached
  rw [same]
  subst a
  exact read
variable {P P' X Y X' Y' : Type} {g n g' n' : ℕ} {xs ys xs' ys' : List Bool}
    {v : P → Role (count ver k) 18 g 17 n (mainBill (count ver k)) X Y xs ys}
    {w : P' → Role (26*k+13) 11 g' 12 n' keyBill X' Y' xs' ys'}
    {main : Reading v (@Claim.main k)} {key : Reading w (@Claim.key k)}
    {cert : Certificate main} {cert' : Certificate key}
    {u : Update cert} {u' : Update cert'}
    {a : Early v} {b : Late v} {a' : Early w} {b' : Late w}
    {size : count ver k ≤ 138*1024+192} {small : k ≤ 1024}
    {first : Fields u a b} {second : Fields u' a' b'}
    {rdr : Book M} {q : P} {q' : P'}

theorem inspect
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)
    (domain : 34 ≤ M) (seen : Recorded db world rdr ver pk small setup c m t ds ds')
    (left : Collected db world HayateLookupRequests.main true
      (rot.restrict (HayateLoggedReader.main small (parameters prof) e (rotation ver k small pk)))
      (m,t) q (normal ver c) ds)
    (right : Collected db world HayateLookupRequests.key false
      (sw.restrict (HayateLoggedReader.key small ver (parameters prof) e (switching ver k small pk)))
      (m,t) q' (normal ver c) ds')
    (out : Packet S P P' prof (count ver k) k) (state : S)
    (value : out state = (c,some ⟨m,t,q,q'⟩)) :
    ready ver size small rot sw (prefixMode ver) domain out pk e (state,rdr) setup := by
  obtain ⟨addr,addr',tapes,tapes'⟩ := seen.split (bill v) (bill w) left.length right.length domain
  obtain ⟨p,hit,_⟩ := left.reads ⟨_,HayateOpeningIndex.bound v⟩
  obtain ⟨x,header,initial,publicData,helper,helper'⟩ := seen.compared.main _ _ hit
  unfold ready
  dsimp only
  rw [value]
  refine ⟨seen.plan,seen.key,⟨m,t,q,q'⟩,p,x,rfl,?_,header,initial,?_,?_,?_⟩
  · exact reached_at rdr domain seen.same addr hit
  · exact ⟨seen.compared.keys,publicData,helper,helper',seen.compared.inner⟩
  · exact left.online rdr domain _ seen.same addr tapes
  exact right.online rdr domain _ seen.same addr' tapes'
/-- The final state may expose any packet interface. The statement of
    the inspection lemma only fixes the value it returned on this run. -/
def Passed
    (rot : Binding (HayatePublicMessages.main prof size small) first)
    (sw : Binding (HayatePublicMessages.key prof size small) second)
    (domain : 34 ≤ M) (rdr : Book M) (pk : Key) (e : ℕ) (setup : Setup)
    (c : Claim k) (m : HayateAuthenticated.Main prof (count ver k))
    (t : HayateAuthenticated.Key prof k) (q : P) (q' : P') :=
  ∀ {S : Type} (out : Packet S P P' prof (count ver k) k) (state : S),
    out state = (c,some ⟨m,t,q,q'⟩) →
    ready ver size small rot sw (prefixMode ver) domain out pk e (state,rdr) setup

inductive Inspected (domain : 34 ≤ M) (rdr : Book M) (cost fee : ℕ)
    (prof : Protocol16BlowupProfile) (pk : Key) (setup : Setup) :
    (ver : Version) → (k e : ℕ) → Claim k →
      HayateAuthenticated.Main prof (count ver k) → HayateAuthenticated.Key prof k → Prop
  | one16 {c : Claim 1}
      {m : HayateAuthenticated.Main prof (count .fused 1)}
      {t : HayateAuthenticated.Key prof 1}
      (q : HayateSingle.Fused cost) (y : HayateSingle.Switching fee)
      (ok : Passed (ver := .fused) (k := 1)
        (HayateClaimRoles.one16 (g := cost) prof
        (rotate 0 (rotation .fused 1 (by decide : 1 ≤ 1024) pk)))
        (HayateClaimRoles.oneKey (g := fee) prof (by decide : count .fused 1 ≤ 138*1024+192) false
        (HayateLoggedReader.switch .fused 0 (switching .fused 1 (by decide : 1 ≤ 1024) pk)))
        domain rdr pk 0 setup c m t q y) :
      Inspected domain rdr cost fee prof pk setup .fused 1 0 c m t
  | one17 {c : Claim 1}
      {m : HayateAuthenticated.Main prof (count .prefixed 1)}
      {t : HayateAuthenticated.Key prof 1}
      (q : HayateSingle.Prefixed cost) (y : HayateSingle.Switching fee)
      (ok : Passed (ver := .prefixed) (k := 1)
        (HayateClaimRoles.one17 (g := cost) prof
        (rotate 0 (rotation .prefixed 1 (by decide : 1 ≤ 1024) pk)))
        (HayateClaimRoles.oneKey (g := fee) prof (by decide : count .prefixed 1 ≤ 138*1024+192) true
        (HayateLoggedReader.switch .prefixed 0 (switching .prefixed 1 (by decide : 1 ≤ 1024) pk)))
        domain rdr pk 0 setup c m t q y) :
      Inspected domain rdr cost fee prof pk setup .prefixed 1 0 c m t
  | fused {b : HayateNative.Batch} {c : Claim b.gates}
      {m : HayateAuthenticated.Main prof (count .fused b.gates)}
      {t : HayateAuthenticated.Key prof b.gates}
      (q : HayateNative.Fused b cost) (y : HayateNative.Switching b fee)
      (ok : Passed (ver := .fused) (k := b.gates)
        (HayateClaimRoles.fused (g := cost) prof b
        (rotate b.bits (rotation .fused b.gates b.size pk)))
        (HayateClaimRoles.keys (g := fee) prof b b.limits.2.1 false
        (HayateLoggedReader.switch .fused b.bits (switching .fused b.gates b.size pk)))
        domain rdr pk b.bits setup c m t q y) :
      Inspected domain rdr cost fee prof pk setup .fused b.gates b.bits c m t
  | prefixed {b : HayateNative.Batch} {c : Claim b.gates}
      {m : HayateAuthenticated.Main prof (count .prefixed b.gates)}
      {t : HayateAuthenticated.Key prof b.gates}
      (q : HayateNative.Prefixed b cost) (y : HayateNative.Switching b fee)
      (ok : Passed (ver := .prefixed) (k := b.gates)
        (HayateClaimRoles.prefixed (g := cost) prof b
        (rotate b.bits (rotation .prefixed b.gates b.size pk)))
        (HayateClaimRoles.keys (g := fee) prof b b.limits.2.2 true
        (HayateLoggedReader.switch .prefixed b.bits (switching .prefixed b.gates b.size pk)))
        domain rdr pk b.bits setup c m t q y) :
      Inspected domain rdr cost fee prof pk setup .prefixed b.gates b.bits c m t
theorem inspected {cost fee : ℕ} (domain : 34 ≤ M)
    (seen : Recorded db world rdr ver pk small setup c m t ds ds')
    (done : Decoded db world cost fee prof ds ds' ver k e
      (rotation ver k small pk) (switching ver k small pk) m t c) :
    Inspected domain rdr cost fee prof pk setup ver k e c m t := by
  generalize hs : rotation ver k small pk = a at done
  generalize hl : switching ver k small pk = b at done
  cases done with
  | one16 q y left right =>
    subst_vars
    refine .one16 q y ?_
    intro S out st value
    exact inspect (ver := .fused) (k := 1) (size := (by decide : count .fused 1 ≤ 138*1024+192)) (e := 0)
      (HayateClaimRoles.one16 (g := cost) prof
        (rotate 0 (rotation .fused 1 (by decide : 1 ≤ 1024) pk)))
      (HayateClaimRoles.oneKey (g := fee) prof (by decide : count .fused 1 ≤ 138*1024+192) false
        (HayateLoggedReader.switch .fused 0 (switching .fused 1 (by decide : 1 ≤ 1024) pk)))
      domain seen left right out st value
  | one17 q y left right =>
    subst_vars
    refine .one17 q y ?_
    intro S out st value
    exact inspect (ver := .prefixed) (k := 1) (size := (by decide : count .prefixed 1 ≤ 138*1024+192)) (e := 0)
      (HayateClaimRoles.one17 (g := cost) prof
        (rotate 0 (rotation .prefixed 1 (by decide : 1 ≤ 1024) pk)))
      (HayateClaimRoles.oneKey (g := fee) prof (by decide : count .prefixed 1 ≤ 138*1024+192) true
        (HayateLoggedReader.switch .prefixed 0 (switching .prefixed 1 (by decide : 1 ≤ 1024) pk)))
      domain seen left right out st value
  | @fused b _ _ _ _ _ q y left right =>
    subst_vars
    refine .fused q y ?_
    intro S out st value
    exact inspect (ver := .fused) (k := b.gates) (size := b.limits.2.1) (e := b.bits)
      (HayateClaimRoles.fused (g := cost) prof b
        (rotate b.bits (rotation .fused b.gates b.size pk)))
      (HayateClaimRoles.keys (g := fee) prof b b.limits.2.1 false
        (HayateLoggedReader.switch .fused b.bits (switching .fused b.gates b.size pk)))
      domain seen left right out st value
  | @prefixed b _ _ _ _ _ q y left right =>
    subst_vars
    refine .prefixed q y ?_
    intro S out st value
    exact inspect (ver := .prefixed) (k := b.gates) (size := b.limits.2.2) (e := b.bits)
      (HayateClaimRoles.prefixed (g := cost) prof b
        (rotate b.bits (rotation .prefixed b.gates b.size pk)))
      (HayateClaimRoles.keys (g := fee) prof b b.limits.2.2 true
        (HayateLoggedReader.switch .prefixed b.bits (switching .prefixed b.gates b.size pk)))
      domain seen left right out st value
end
end FormalProof4FHE.HasteBoots.HayateRustInspection
