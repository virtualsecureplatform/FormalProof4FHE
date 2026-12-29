module
public import FormalProof4FHE.HasteBoots.HayateRustDecoders

@[expose] public section
/-!
# One circuit claim shared by the two source roles

In V17 the public reader records the sum of the two input ciphertexts.
The prefix equations depend on that same sum. The two role decoders
also use identical batch dimensions, including the number of stack bits.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPairing

open InputIndexedOracle (Input World)
open WhirMultiProof (Cache)
open HayateLocations (Version count keyCount)
open HayateRustScript (phases)
open HayateRustParts (OneFused OnePrefix OneKey ManyFused ManyPrefix ManyKeys
  MainPacket MainStage KeyPacket KeyStage Rotation Switching)
open HayatePublicClaim (normal)
open HayateCircuit (Claim)
open HayateNative (Batch)
open HayatePackedReader (sums)
open HayateRustReader (Collected)
open HayateRustContext (MainPages KeyPages MainReadings KeyReadings)
open HayateParameterBytes (parameters)
open HayateAuthenticated (Main Key)
open HayateLoggedReader (Primary Secondary)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateReadRows (Plan)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 68000
set_option maxRecDepth 25000

variable {w : World} {db : Cache} {f h l m f' h' l' m' : List Input} {v : Version}
    {k e cost fee : ℕ} {pre : Bool} {b : Batch}
    {pkt : MainPacket v k e} {t : MainStage v k} {c : Claim k}
    {pk : KeyPacket k e} {s : KeyStage k}
theorem front (c : Claim k) (i : Fin k) :
    HayateGate.front ((normal .prefixed c).statement.gate i) =
      HayateGate.front (c.statement.gate i) :=
  HayatePublicClaim.front .prefixed _ _

theorem prior_same (c : Claim k) (i : Fin k) :
    HayatePrefixProduct.prior i ((normal .prefixed c).statement.gate i) =
      HayatePrefixProduct.prior i (c.statement.gate i) := by
  funext j side a
  simp only [HayatePrefixProduct.prior,HayateGate.start,front]

theorem same_sums (c : Claim k) (e : ℕ) :
    sums e (normal .prefixed c) = sums e c := by
  simp only [sums,HayatePrefixProduct.tables,HayatePrefixProduct.left,
    HayatePrefixProduct.right,HayatePrefixProduct.finish,prior_same,
    HayateGate.start,HayateGate.plan,front]
  rfl

theorem normal_fused (c : Claim k) : normal .fused c = c := by
  have eq : HayatePublicClaim.pair .fused ∘ c.statement.inputs = c.statement.inputs := rfl
  simp only [normal,eq]

theorem rotation_normal (rows : Rotation w db cost f h l m v k e c pkt t) :
    Rotation w db cost f h l m v k e (normal v c) pkt t := by
  cases rows with
  | single q ok => rw [normal_fused];exact .single q ok
  | batch q ok => rw [normal_fused];exact .batch q ok
  | prefixOne q ok =>
    refine .prefixOne q ⟨ok.early,ok.middle,?_,ok.checks⟩
    simp only [same_sums]
    exact ok.late
  | prefixMany q ok =>
    refine .prefixMany q ⟨ok.early,ok.middle,?_,ok.checks⟩
    simp only [same_sums]
    exact ok.late

theorem key_normal (rows : Switching w db v pre fee f h l m k e c pk s) :
    Switching w db v pre fee f h l m k e (normal v c) pk s := by
  cases rows with
  | single q ok => exact .single q ⟨ok.early,ok.middle,ok.late,ok.checks⟩
  | batch q ok => exact .batch q ⟨ok.early,ok.middle,ok.late,ok.checks⟩
theorem batch_unique {a b : Batch} (gates : a.gates = b.gates) (bits : a.bits = b.bits) :
    a = b := by
  cases a
  cases b
  cases Nat.succ.inj gates
  cases bits
  rfl

theorem key_one {c₀ : Claim 1} {pkt₀ : KeyPacket 1 0} {t₀ : KeyStage 1}
    (rows : Switching w db v pre fee f h l m k e c pk s)
    (size : k = 1) (bits : e = 0)
    (ce : HEq c c₀) (pe : HEq pk pkt₀) (te : HEq s t₀) :
    ∃ q : HayateSingle.Switching fee, OneKey w db v pre f h l m c₀ pkt₀ t₀ q := by
  cases rows with
  | single q ok =>
    cases ce;cases pe;cases te
    exact ⟨q,ok⟩
  | @batch batch _ _ _ q ok =>
    have bound := batch.multiple
    change batch.pred+1 = 1 at size
    omega

theorem key_many {c₀ : Claim b.gates} {pkt₀ : KeyPacket b.gates b.bits} {t₀ : KeyStage b.gates}
    (rows : Switching w db v pre fee f h l m k e c pk s)
    (size : k = b.gates) (bits : e = b.bits)
    (ce : HEq c c₀) (pe : HEq pk pkt₀) (te : HEq s t₀) :
    ∃ q : HayateNative.Switching b fee, ManyKeys w db v pre f h l m c₀ pkt₀ t₀ q := by
  cases rows with
  | single q ok =>
    have bound := b.multiple
    change 1 = b.pred+1 at size
    omega
  | @batch batch _ _ _ q ok =>
    cases batch_unique (a := b) (b := batch) size.symm bits.symm
    cases ce;cases pe;cases te
    exact ⟨q,ok⟩
variable {prof : Protocol16BlowupProfile}

inductive Decoded (db : Cache) (w : World) (cost fee : ℕ) (prof : Protocol16BlowupProfile)
    (first second : List Input) :
    (v : Version) → (k e : ℕ) → Primary v k → Secondary k →
      Main prof (count v k) → Key prof k → Claim k → Prop
  | one16 {a : Primary .fused 1} {a' : Secondary 1}
      {u : Main prof (count .fused 1)} {t : Key prof 1} {c : Claim 1}
      (q : HayateSingle.Fused cost) (y : HayateSingle.Switching fee)
      (rotation : Collected db w HayateLookupRequests.main true
        (HayateLoggedReader.one16 prof (parameters prof) a) (u,t) q (normal .fused c) first)
      (key : Collected db w HayateLookupRequests.key false
        (HayateLoggedReader.oneKey prof (parameters prof) .fused (by decide : count .fused 1 ≤ 138*1024+192) false a')
        (u,t) y (normal .fused c) second) :
      Decoded db w cost fee prof first second .fused 1 0 a a' u t c
  | one17 {a : Primary .prefixed 1} {a' : Secondary 1}
      {u : Main prof (count .prefixed 1)} {t : Key prof 1} {c : Claim 1}
      (q : HayateSingle.Prefixed cost) (y : HayateSingle.Switching fee)
      (rotation : Collected db w HayateLookupRequests.main true
        (HayateLoggedReader.one17 prof (parameters prof) a) (u,t) q (normal .prefixed c) first)
      (key : Collected db w HayateLookupRequests.key false
        (HayateLoggedReader.oneKey prof (parameters prof) .prefixed (by decide : count .prefixed 1 ≤ 138*1024+192) true a')
        (u,t) y (normal .prefixed c) second) :
      Decoded db w cost fee prof first second .prefixed 1 0 a a' u t c
  | fused {b : Batch} {a : Primary .fused b.gates} {a' : Secondary b.gates}
      {u : Main prof (count .fused b.gates)} {t : Key prof b.gates} {c : Claim b.gates}
      (q : HayateNative.Fused b cost) (y : HayateNative.Switching b fee)
      (rotation : Collected db w HayateLookupRequests.main true
        (HayateLoggedReader.fused prof (parameters prof) b a) (u,t) q (normal .fused c) first)
      (key : Collected db w HayateLookupRequests.key false
        (HayateLoggedReader.keys prof (parameters prof) .fused b b.limits.2.1 false a')
        (u,t) y (normal .fused c) second) :
      Decoded db w cost fee prof first second .fused b.gates b.bits a a' u t c
  | prefixed {b : Batch} {a : Primary .prefixed b.gates} {a' : Secondary b.gates}
      {u : Main prof (count .prefixed b.gates)} {t : Key prof b.gates} {c : Claim b.gates}
      (q : HayateNative.Prefixed b cost) (y : HayateNative.Switching b fee)
      (rotation : Collected db w HayateLookupRequests.main true
        (HayateLoggedReader.prefixed prof (parameters prof) b a) (u,t) q (normal .prefixed c) first)
      (key : Collected db w HayateLookupRequests.key false
        (HayateLoggedReader.keys prof (parameters prof) .prefixed b b.limits.2.2 true a')
        (u,t) y (normal .prefixed c) second) :
      Decoded db w cost fee prof first second .prefixed b.gates b.bits a a' u t c
def prefixMode : Version → Bool
  | .fused => false
  | .prefixed => true

variable {lim : count v k ≤ 138*1024+192} {small : k ≤ 1024}
    {u : Main prof (count v k)} {y : Key prof k} {a : Primary v k} {a' : Secondary k}
    {p : Plan (count v k)} {p' : Plan (keyCount k)} {eq : p'.count = keyCount k}
    {ct ct' : Digest}

theorem decode_normal (main : Rotation w db cost f h l m v k e c pkt t)
    (sw : Switching w db v (prefixMode v) fee f' h' l' m' k e c pk s)
    (left : (HayateParcel.main u y lim small).sent.stage = t)
    (right : (HayateParcel.key u y lim small).sent.stage = s)
    (actual : Claim k) (same : c = normal v actual)
    (pages : MainPages db w e lim small a p ct c u y f h l m)
    (pages' : KeyPages db w v e lim small a' p' ct' c u y f' h' l' m')
    (reads : MainReadings db w e p ct u m)
    (reads' : KeyReadings db w v e small p' eq ct' y m') :
    Decoded db w cost fee prof (phases f h l m) (phases f' h' l' m') v k e a a' u y actual := by
  cases main with
  | single q ok =>
    obtain ⟨z,key⟩ := key_one sw rfl rfl HEq.rfl HEq.rfl HEq.rfl
    subst_vars
    exact .one16 q z (HayateRustDecoders.one16 ok pages reads)
      (HayateRustDecoders.oneKey key pages' reads')
  | prefixOne q ok =>
    obtain ⟨z,key⟩ := key_one sw rfl rfl HEq.rfl HEq.rfl HEq.rfl
    subst_vars
    exact .one17 q z (HayateRustDecoders.one17 ok pages reads)
      (HayateRustDecoders.oneKey key pages' reads')
  | @batch b _ _ _ q ok =>
    obtain ⟨z,key⟩ := key_many (b := b) sw rfl rfl HEq.rfl HEq.rfl HEq.rfl
    subst_vars
    exact .fused q z (HayateRustDecoders.fused ok pages reads)
      (HayateRustDecoders.keys key pages' reads')
  | @prefixMany b _ _ _ q ok =>
    obtain ⟨z,key⟩ := key_many (b := b) sw rfl rfl HEq.rfl HEq.rfl HEq.rfl
    subst_vars
    exact .prefixed q z (HayateRustDecoders.prefixed ok pages reads)
      (HayateRustDecoders.keys key pages' reads')

theorem decode (main : Rotation w db cost f h l m v k e c pkt t)
    (sw : Switching w db v (prefixMode v) fee f' h' l' m' k e c pk s)
    (left : (HayateParcel.main u y lim small).sent.stage = t)
    (right : (HayateParcel.key u y lim small).sent.stage = s)
    (pages : MainPages db w e lim small a p ct (normal v c) u y f h l m)
    (pages' : KeyPages db w v e lim small a' p' ct' (normal v c) u y f' h' l' m')
    (reads : MainReadings db w e p ct u m)
    (reads' : KeyReadings db w v e small p' eq ct' y m') :
    Decoded db w cost fee prof (phases f h l m) (phases f' h' l' m') v k e a a' u y c :=
  decode_normal (rotation_normal main) (key_normal sw) left right c rfl pages pages' reads reads'
end
end FormalProof4FHE.HasteBoots.HayateRustPairing
