module
public import FormalProof4FHE.HasteBoots.HayateRustContext

@[expose] public section
/-!
# The concrete role decoders at all six entry points

One V16 or V17 reader runs before the key reader. Both consume
the same authenticated pair and the same claim.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustDecoders

open InputIndexedOracle (Input World)
open HayateRustScript (At Read phases Sizes)
open HayateRustReader (Collected Prepared SameAt Slots collect)
open HayateRustContext (MainPages KeyPages MainReadings KeyReadings mainPlan keyPlan)
open HayateRustParts (OneFused OnePrefix OneKey ManyFused ManyPrefix ManyKeys
  MainPacket MainStage KeyPacket KeyStage)
open HayateOpeningIndex (beginAt)
open HayatePackedReader (gate sums extract)
open HayatePackedRotation (product)
open HayatePackedSwitching (input)
open HayateRustAccess (page)
open HayateHistory (Page)
open WhirMultiProof (Cache)
open HayateLocations (Version count keyCount)
open HayateCircuit (Claim)
open HayateReadRows (Plan)
open NativeRootMessage (Digest)
open HayateLoggedReader (Primary Secondary)
open HayateParameterBytes (parameters)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateAuthenticated (Main Key)
open HayateNative (Batch)
open scoped Classical
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 80000

variable {db : Cache} {w : World} {f h l m : List Input} {z : Page} {i : ℕ}
    {v : Version} {k e cost : ℕ} {prof : Protocol16BlowupProfile}
    {ct : Digest} {pre : Bool} {b : Batch}

theorem first_opening {d j n : ℕ} {xs ys bs : List Bool} (len : Sizes f h l m d j n bs xs ys) :
    beginAt xs j n ys = f.length+h.length+l.length := by
  rw [beginAt,len.early,len.lookup,len.late]
theorem main_verified {v k e} (lim : count v k ≤ 138*1024+192) (small : k ≤ 1024)
    {u : Main prof (count v k)} {p : Plan (count v k)}
    (t : Key prof k) (ok : MainReadings db w e p ct u m) :
    HayateRustReader.Opened db w (HayatePublicMessages.main prof lim small) (u,t) m := by
  constructor
  have same : ((HayatePublicMessages.main prof lim small).wrap (u,t)).sent =
      HayateCommitted.main u := rfl
  rw [same]
  exact ok.1
theorem one16 {a : Primary .fused 1} {p : Plan (count .fused 1)}
    {u : Main prof (count .fused 1)} {t : Key prof 1}
    {claim : Claim 1} {pkt : MainPacket .fused 1 0} {q : HayateSingle.Fused cost}
    (ok : OneFused w db f h l m claim pkt
      (HayateParcel.main u t (by decide) (by decide)).sent.stage q)
    (pages : MainPages db w 0 (by decide) (by decide) a p ct claim u t f h l m)
    (reads : MainReadings db w 0 p ct u m) :
    Collected db w HayateLookupRequests.main true
      (HayateLoggedReader.one16 (g := cost) prof (parameters prof) a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim 1 => (product .fused (k := 0) (by decide),gate c 0)
  let reader := HayateNativeReader.one16 (g := cost) prof
  let source := HayateClaimRoles.rotate 0 HayateSingle.mainEarly.length (by decide : 1 ≤ 1024)
    tables (HayateLoggedReader.rotate 0 a)
  let view := fun z i => reader z (mainPlan .fused 1 0 p ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.one16 (g := cost) prof (parameters prof) a)
    (x := (u,t)) (q := q) (slot := 0) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact main_verified (by decide) (by decide) t reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
theorem one17 {a : Primary .prefixed 1} {p : Plan (count .prefixed 1)}
    {u : Main prof (count .prefixed 1)} {t : Key prof 1}
    {claim : Claim 1} {pkt : MainPacket .prefixed 1 0} {q : HayateSingle.Prefixed cost}
    (ok : OnePrefix w db f h l m claim pkt
      (HayateParcel.main u t (by decide) (by decide)).sent.stage q)
    (pages : MainPages db w 0 (by decide) (by decide) a p ct claim u t f h l m)
    (reads : MainReadings db w 0 p ct u m) :
    Collected db w HayateLookupRequests.main true
      (HayateLoggedReader.one17 (g := cost) prof (parameters prof) a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim 1 => (product .prefixed (k := 0) (by decide),sums 0 c)
  let reader := HayateNativeReader.one17 (g := cost) prof
  let source := HayateClaimRoles.rotate 0 HayateSingle.mainEarly.length (by decide : 1 ≤ 1024)
    tables (HayateLoggedReader.rotate 0 a)
  let view := fun z i => reader z (mainPlan .prefixed 1 0 p ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.one17 (g := cost) prof (parameters prof) a)
    (x := (u,t)) (q := q) (slot := 0) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact main_verified (by decide) (by decide) t reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
theorem fused {a : Primary .fused b.gates} {p : Plan (count .fused b.gates)}
    {u : Main prof (count .fused b.gates)} {t : Key prof b.gates}
    {claim : Claim b.gates} {pkt : MainPacket .fused b.gates b.bits}
    {q : HayateNative.Fused b cost}
    (ok : ManyFused w db f h l m claim pkt
      (HayateParcel.main u t b.limits.2.1 b.size).sent.stage q)
    (pages : MainPages (v := .fused) (k := b.gates) db w b.bits b.limits.2.1 b.size a p ct claim u t f h l m)
    (reads : MainReadings db w b.bits p ct u m) :
    Collected db w HayateLookupRequests.main true
      (HayateLoggedReader.fused (g := cost) prof (parameters prof) b a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim b.gates => (product .fused b.size,gate c)
  let reader := HayateNativeReader.fused (g := cost) prof b
  let source := HayateClaimRoles.rotate b.bits HayateSchedule.mainEarly.length b.size
    tables (HayateLoggedReader.rotate b.bits a)
  let view := fun z i => reader z (mainPlan .fused b.gates b.bits p ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.fused (g := cost) prof (parameters prof) b a)
    (x := (u,t)) (q := q) (slot := 0) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact main_verified (v := .fused) (k := b.gates) b.limits.2.1 b.size t reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
theorem prefixed {a : Primary .prefixed b.gates} {p : Plan (count .prefixed b.gates)}
    {u : Main prof (count .prefixed b.gates)} {t : Key prof b.gates}
    {claim : Claim b.gates} {pkt : MainPacket .prefixed b.gates b.bits}
    {q : HayateNative.Prefixed b cost}
    (ok : ManyPrefix w db f h l m claim pkt
      (HayateParcel.main u t b.limits.2.2 b.size).sent.stage q)
    (pages : MainPages (v := .prefixed) (k := b.gates) db w b.bits b.limits.2.2 b.size a p ct claim u t f h l m)
    (reads : MainReadings db w b.bits p ct u m) :
    Collected db w HayateLookupRequests.main true
      (HayateLoggedReader.prefixed (g := cost) prof (parameters prof) b a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim b.gates => (product .prefixed b.size,sums b.bits c)
  let reader := HayateNativeReader.prefixed (g := cost) prof b
  let source := HayateClaimRoles.rotate b.bits HayateSchedule.mainEarly.length b.size
    tables (HayateLoggedReader.rotate b.bits a)
  let view := fun z i => reader z (mainPlan .prefixed b.gates b.bits p ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.prefixed (g := cost) prof (parameters prof) b a)
    (x := (u,t)) (q := q) (slot := 0) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact main_verified (v := .prefixed) (k := b.gates) b.limits.2.2 b.size t reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
theorem key_verified (lim : count v k ≤ 138*1024+192) (small : k ≤ 1024)
    (u : Main prof (count v k)) {t : Key prof k} {r : Plan (keyCount k)}
    {eq : r.count = keyCount k} (ok : KeyReadings db w v e small r eq ct t m) :
    HayateRustReader.Opened db w (HayatePublicMessages.key prof lim small) (u,t) m := by
  constructor
  have same : ((HayatePublicMessages.key prof lim small).wrap (u,t)).sent =
      HayateCommitted.key small t := rfl
  rw [same]
  exact ok.1
theorem oneKey {a : Secondary 1} {r : Plan (keyCount 1)}
    {eq : r.count = keyCount 1} {lim : count v 1 ≤ 138*1024+192}
    {u : Main prof (count v 1)} {t : Key prof 1}
    {claim : Claim 1} {pkt : KeyPacket 1 0} {q : HayateSingle.Switching cost}
    (ok : OneKey w db v pre f h l m claim pkt
      (HayateParcel.key u t lim (by decide : 1 ≤ 1024)).sent.stage q)
    (pages : KeyPages db w v 0 lim (by decide : 1 ≤ 1024) a r ct claim u t f h l m)
    (reads : KeyReadings db w v 0 (by decide : 1 ≤ 1024) r eq ct t m) :
    Collected db w HayateLookupRequests.key false
      (HayateLoggedReader.oneKey (g := cost) prof (parameters prof) v lim pre a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim 1 => (input (0 : Fin 1) (c.handoff 0),
    HayatePackedSwitching.product v (k := 0) (by decide),extract c 0)
  let reader := HayateNativeReader.oneKey (g := cost) prof lim pre
  let source := HayateClaimRoles.switch 0 HayateSingle.keyEarly.length (by decide : 1 ≤ 1024)
    tables (HayateLoggedReader.switch v 0 a)
  let view := fun z i => reader z (keyPlan v 1 0 r eq ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.oneKey (g := cost) prof (parameters prof) v lim pre a)
    (x := (u,t)) (q := q) (slot := 1) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact key_verified lim (by decide : 1 ≤ 1024) u reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit eq
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
theorem keys {a : Secondary b.gates} {r : Plan (keyCount b.gates)}
    {eq : r.count = keyCount b.gates} {lim : count v b.gates ≤ 138*1024+192}
    {u : Main prof (count v b.gates)} {t : Key prof b.gates}
    {claim : Claim b.gates} {pkt : KeyPacket b.gates b.bits} {q : HayateNative.Switching b cost}
    (ok : ManyKeys w db v pre f h l m claim pkt
      (HayateParcel.key u t lim b.size).sent.stage q)
    (pages : KeyPages db w v b.bits lim b.size a r ct claim u t f h l m)
    (reads : KeyReadings db w v b.bits b.size r eq ct t m) :
    Collected db w HayateLookupRequests.key false
      (HayateLoggedReader.keys (g := cost) prof (parameters prof) v b lim pre a) (u,t) q claim (phases f h l m) := by
  let tables := fun c : Claim b.gates => ((fun j => input j (c.handoff j)),
    HayatePackedSwitching.product v b.size,extract c)
  let reader := HayateNativeReader.switching (g := cost) prof b lim pre
  let source := HayateClaimRoles.switch b.bits (HayateSchedule.keyEarly b.gates).length b.size
    tables (HayateLoggedReader.switch v b.bits a)
  let view := fun z i => reader z (keyPlan v b.gates b.bits r eq ct z i,tables claim)
  refine collect (rule := HayateLoggedReader.keys (g := cost) prof (parameters prof) v b lim pre a)
    (x := (u,t)) (q := q) (slot := 1) (run := reader) (provide := source) (view := view) ok.checks
    rfl ?_ ⟨ok.early,ok.middle,ok.late,reads.2⟩ ⟨rfl,?_⟩
  · exact key_verified lim b.size u reads
  intro i z hit
  obtain ⟨sent,log,y,issued,row,hdr⟩ := pages.process tables hit eq
  have sz := ok.checks.sizes
  rw [sz.early] at issued hdr
  refine ⟨⟨sent,log⟩,(y,tables claim),issued,⟨rfl,?_,rfl,?_⟩,hdr⟩
  · rw [sz.early] at row
    exact row.registry
  intro after
  rw [first_opening sz] at after
  rw [sz.early] at row
  rw [sz.early] at after
  exact row.recovery after
end
end FormalProof4FHE.HasteBoots.HayateRustDecoders
