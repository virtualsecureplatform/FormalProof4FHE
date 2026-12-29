module
public import FormalProof4FHE.HasteBoots.HayateRustOuter
public import FormalProof4FHE.HasteBoots.HayateParameterBytes

@[expose] public section
/-!
# Public input and lookup context of the source reader

Each page is interpreted at its original offset. Before the opening
the header may still omit a delayed commitment or the child context.
The opening uses that call's layout, commitments and matrix digest.
The WHIR context enters the plan when the instance first appears.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustContext

open InputIndexedOracle (Input World)
open HayateRustScript (At Read phases)
open HayateRustReader (Collected Prepared SameAt Slots)
open HayateRustAccess (page)
open HayateRustOuter (reading)
open HayateHistory (Page)
open HayateProfiles (Tape)
open WhirMultiProof (Cache)
open HayateLocations (Version count keyCount)
open HayateCircuit (Claim)
open HayateReadRows (Plan)
open NativeRootMessage (Digest)
open HayateDeferredParser (readEntry)
open HayateLoggedReader (Primary Secondary rotationLog switchingLog mainOrder keyOrder)
open HayateDigestLog (logged)
open HayatePublicMessages (publicHeader stamp)
open HayateNativeReader (Rotation Switch header)
open HayateParameterBytes (parameters)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateAuthenticated (Main Key)
open scoped Classical
noncomputable section

set_option maxRecDepth 25000
set_option maxHeartbeats 260000

variable {db : Cache} {w : World} {f h l m ds : List Input} {z : Page} {i : ℕ}
    {v : Version} {k e : ℕ} {small : k ≤ 1024} {claim : Claim k}
    {lim : count v k ≤ 138*1024+192} {prof : Protocol16BlowupProfile}
    {p : Plan (count v k)} {r : Plan (keyCount k)} {eq : r.count = keyCount k}
    {ct : Digest} {a : Primary v k} {b : Secondary k}
    {u : Main prof (count v k)} {t : Key prof k} {A : Type}
def mainPlan (v : Version) (k e : ℕ) (p : Plan (count v k)) (ct : Digest)
    (z : Page) (i : ℕ) : Rotation (count v k) :=
  ⟨p,0,HayateLookupRead.rotation v k e z i,readEntry p ct true k z⟩

def keyPlan (v : Version) (k e : ℕ) (r : Plan (keyCount k)) (eq : r.count = keyCount k)
    (ct : Digest) (z : Page) (i : ℕ) : Switch (keyCount k) :=
  ⟨r,eq,HayateLookupRead.switching v k e z i,readEntry r ct false k z⟩

def past (w : World) (ds : List Input) (i : ℕ) := (ds.map (page w)).take i

theorem past_length (w : World) (hit : At db ds i z) : (past w ds i).length = i := by
  obtain ⟨addr,loc,_⟩ := hit
  rw [past,List.length_take,List.length_map,Nat.min_eq_left
    (List.getElem?_eq_some_iff.mp loc).choose.le]

def MainPages (db : Cache) (w : World) (e : ℕ) (lim : count v k ≤ 138*1024+192)
    (small : k ≤ 1024) (a : Primary v k) (p : Plan (count v k)) (ct : Digest)
    (claim : Claim k) (u : Main prof (count v k)) (t : Key prof k)
    (f h l m : List Input) :=
  ∀ (i : ℕ) (z : Page), At db (phases f h l m) i z →
    let pre := past w (phases f h l m) i
    let s := HayatePublicMessages.main prof lim small
    ∃ y : HayateRecordedNames.Main v k,
      a z pre = some (y,claim) ∧
      rotationLog (logged db) (parameters prof) e y z ∧
      mainOrder e pre small y z ∧
      HayateGeometryPlans.Consistent v k ((y.plan e z).plan small).rows z ∧
      HayateGeometryBindings.Matches HayateLookupRequests.main (2^e*2^21) 0 z
        ((y.plan e z).expected e) ∧
      publicHeader s (i < f.length) (header ((y.plan e z).plan small).rows) =
        stamp s (i < f.length) (u,t) ∧
      (f.length+h.length+l.length ≤ i → ((y.plan e z).plan small).rows = reading p true z ∧ y.matrix = ct)

def KeyPages (db : Cache) (w : World) (v : Version) (e : ℕ) (lim : count v k ≤ 138*1024+192)
    (small : k ≤ 1024) (b : Secondary k) (r : Plan (keyCount k)) (ct : Digest)
    (claim : Claim k) (u : Main prof (count v k)) (t : Key prof k)
    (f h l m : List Input) :=
  ∀ (i : ℕ) (z : Page), At db (phases f h l m) i z →
    let pre := past w (phases f h l m) i
    let s := HayatePublicMessages.key prof lim small
    ∃ y : HayateRecordedNames.Key k,
      b z pre = some (y,claim) ∧
      switchingLog (logged db) v (parameters prof) e y z ∧
      keyOrder e pre small v y z ∧
      HayateGeometryBindings.Matches HayateLookupRequests.key (k*2^11) 18 z
        ((y.plan v e z).expected e) ∧
      publicHeader s (i < f.length) (header ((y.plan v e z).plan small).rows) =
        stamp s (i < f.length) (u,t) ∧
      (f.length+h.length+l.length ≤ i → ((y.plan v e z).plan small).rows = reading r false z ∧ y.matrix = ct)
structure RowAt (v : Version) (e : ℕ) (p : Plan (count v k)) (ct : Digest)
    (i start opening : ℕ) (z : Page) (q : Rotation (count v k)) : Prop where
  registry : q.lookup = HayateLookupRead.rotation v k e z (i-start)
  recovery : opening ≤ i → HayateNativeReader.rotate q z =
    HayateNativeReader.rotate (mainPlan v k e p ct z (i-start)) z

structure KeyAt (v : Version) (k e : ℕ) (r : Plan (keyCount k)) (eq : r.count = keyCount k)
    (ct : Digest) (i start opening : ℕ) (z : Page) (q : Switch (keyCount k)) : Prop where
  registry : q.lookup = HayateLookupRead.switching v k e z (i-start)
  recovery : opening ≤ i → HayateNativeReader.switch q z =
    HayateNativeReader.switch (keyPlan v k e r eq ct z (i-start)) z

theorem MainPages.process (pages : MainPages db w e lim small a p ct claim u t f h l m)
    (tables : Claim k → A) (hit : At db (phases f h l m) i z) :
    let pre := past w (phases f h l m) i
    let s := HayatePublicMessages.main prof lim small
    (∃ y, HayateLoggedReader.rotate e a z pre = some (y,claim)) ∧
    HayateLoggedReader.main small (parameters prof) e a db claim z pre ∧
    ∃ q, HayateClaimRoles.rotate e f.length small tables (HayateLoggedReader.rotate e a) z pre =
        some (q,tables claim) ∧
      RowAt v e p ct i f.length (f.length+h.length+l.length) z q ∧
      publicHeader s (i < f.length) (header q.rows) = stamp s (i < f.length) (u,t) := by
  obtain ⟨y,read,log,order,shape,names,hdr,full⟩ := pages i z hit
  let pre := past w (phases f h l m) i
  have sent : HayateLoggedReader.rotate e a z pre = some (y.plan e z,claim) := by
    rw [HayateLoggedReader.rotate,read];rfl
  let x := (y.plan e z).plan small
  let q : Rotation (count v k) :=
    ⟨x.rows,x.inner,HayateLookupRead.rotation v k e z (i-f.length),
      readEntry x.rows y.matrix true k z⟩
  refine ⟨⟨_,sent⟩,⟨y,read,log,order⟩,q,?_,⟨rfl,?_⟩,hdr⟩
  · have issued := (HayateGeometryReader.rotated (e := e) small
        (HayatePackedReader.project (fun a b => (a,tables b)) (HayateLoggedReader.rotate e a))
        z pre (x,tables claim)).mpr
      ⟨(y.plan e z,tables claim),by rw [HayatePackedReader.project,sent];rfl,shape,names,rfl⟩
    rw [HayateClaimRoles.rotate,HayateSparseReader.fill,HayateRegistryReader.rotate,issued]
    simp only [Option.map_some]
    rw [show pre.length = i from past_length w hit]
    rfl
  intro lo
  obtain ⟨hp,hc⟩ := full lo
  change x.rows = reading p true z at hp
  unfold q HayateNativeReader.rotate mainPlan
  rw [hp,hc]
  exact HayateRustOuter.rotate p z k ct
theorem KeyPages.process (pages : KeyPages db w v e lim small b r ct claim u t f h l m)
    (tables : Claim k → A) (hit : At db (phases f h l m) i z) (eq : r.count = keyCount k) :
    let pre := past w (phases f h l m) i
    let s := HayatePublicMessages.key prof lim small
    (∃ y, HayateLoggedReader.switch v e b z pre = some (y,claim)) ∧
    HayateLoggedReader.key small v (parameters prof) e b db claim z pre ∧
    ∃ q, HayateClaimRoles.switch e f.length small tables (HayateLoggedReader.switch v e b) z pre =
        some (q,tables claim) ∧
      KeyAt v k e r eq ct i f.length (f.length+h.length+l.length) z q ∧
      publicHeader s (i < f.length) (header q.rows) = stamp s (i < f.length) (u,t) := by
  obtain ⟨y,read,log,order,names,hdr,full⟩ := pages i z hit
  let pre := past w (phases f h l m) i
  have sent : HayateLoggedReader.switch v e b z pre = some (y.plan v e z,claim) := by
    rw [HayateLoggedReader.switch,read];rfl
  let x := (y.plan v e z).plan small
  let q : Switch (keyCount k) :=
    ⟨x.rows,x.size,HayateLookupRead.switching v k e z (i-f.length),
      readEntry x.rows y.matrix false k z⟩
  refine ⟨⟨_,sent⟩,⟨y,read,log,order⟩,q,?_,⟨rfl,?_⟩,hdr⟩
  · have issued := (HayateGeometryReader.switched (e := e) small
        (HayatePackedReader.project (fun a c => (a,tables c)) (HayateLoggedReader.switch v e b))
        z pre (x,tables claim)).mpr
      ⟨(y.plan v e z,tables claim),by rw [HayatePackedReader.project,sent];rfl,names,rfl⟩
    rw [HayateClaimRoles.switch,HayateSparseReader.fillKey,HayateRegistryReader.switch,issued]
    simp only [Option.map_some]
    rw [show pre.length = i from past_length w hit]
    rfl
  intro lo
  obtain ⟨hp,hc⟩ := full lo
  change x.rows = reading r false z at hp
  subst ct
  exact HayateRustOuter.switch x.rows r z k y.matrix x.size eq hp
def MainReadings (db : Cache) (w : World) (e : ℕ) (p : Plan (count v k)) (ct : Digest)
    (u : Main prof (count v k)) (m : List Input) :=
  u.check.verify db (m.map (page w)) ∧
  Read db m fun i z => HayateNativeReader.rotate (mainPlan v k e p ct z 0) z i =
    some (HayateAnnouncements.main u i)

def KeyReadings (db : Cache) (w : World) (v : Version) (e : ℕ) (small : k ≤ 1024)
    (r : Plan (keyCount k)) (eq : r.count = keyCount k) (ct : Digest)
    (t : Key prof k) (m : List Input) :=
  (t.check small).verify db (m.map (page w)) ∧
  Read db m fun i z => HayateNativeReader.switch (keyPlan v k e r eq ct z 0) z i =
    some (HayateAnnouncements.key t i)

theorem MainReadings.sent (reads : MainReadings db w e p ct u m)
    {addr : ℕ → ℕ} :
    Read db m fun i z => HayateNativeReader.rotate (mainPlan v k e p ct z (addr i)) z i =
      some (HayateAnnouncements.main u i) :=
  reads.2

theorem KeyReadings.sent (reads : KeyReadings db w v e small r eq ct t m)
    {addr : ℕ → ℕ} :
    Read db m fun i z => HayateNativeReader.switch (keyPlan v k e r eq ct z (addr i)) z i =
      some (HayateAnnouncements.key t i) :=
  reads.2
end
end FormalProof4FHE.HasteBoots.HayateRustContext
