module
public import FormalProof4FHE.HasteBoots.HayateJointSingle

@[expose] public section
/-! Canonical PBS correctness and extraction for both single-gate
layouts. The two roles share the same statement, handoff and page. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

open HayateNative (FusedGate FusedOut Prefix PrefixOut KeyOut accTrack Product)
open HayateAffine (Public)
open HayateSingle (Plain mainX keyX fusedY prefixY keyY sole)
open HayateLocations (Version)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open HayatePackedCertificates (blind key)

variable {a : Setup} {log : Log}

namespace Single

variable {c : Statement 1} {page : Stream}

namespace Fused
variable {v : Fused g} {z : FusedResult} {channel : Channel 2 162}

structure Registered (v : Fused g) (z : FusedResult) (c : Statement 1) (page : Stream) : Prop where
  read : Provided (rotationPlan .fused 1 0) page 0 (v.backend.registry z.x).data.tasks
  prod : HayatePackedRotation.product .fused (k := 0) (by decide) = v.product.data
  tests : (HayatePackedReader.gate c 0).1 = v.gate.residual
  mono : (HayatePackedReader.gate c 0).2 = v.gate.mono.tables

theorem map (reg : v.Registered z c page) (i : Fin 1) :
    HayateRotationMap.Fused (k := 0) (e := 0) (blind .fused c) v.product.data (v.backend.registry z.x)
      v.gate i (c.statement.gate i) (c.handoff i) := by
  obtain rfl : i = 0 := by omega
  rw [← reg.prod]
  exact HayatePackedFused.layout (k := 0) (e := 0) (c.statement.gate 0) (by decide) 0 (c.handoff 0) _
    (HayateRecognizeLookup.main (k := 1) (e := 0) 0 le_rfl (v.backend.address z.x) reg.read)
    v.gate reg.tests.symm reg.mono.symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page)
    (pass : Passed (i := 2) v.role z channel (blind .fused c) a log) : c.main := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inr rfl) safe
  have hd := plain (v := v.product) (p := pool a 2 channel.word) (x := z.x) (u := u) hm
  intro i
  exact HayateRotation.fused (HayateRotationMap.fused (map reg i) (v.backend.address z.x)
    le_rfl base known) hd hs hl.1 hl.2
end Fused

namespace Prefixed
variable {v : Prefixed g} {z : PrefixResult} {channel : Channel 2 156}

structure Registered (v : Prefixed g) (z : PrefixResult) (c : Statement 1) (page : Stream) : Prop where
  read : Provided (rotationPlan .prefixed 1 0) page 0 (v.backend.registry z.x).data.tasks
  prod : HayatePackedRotation.product .prefixed (k := 0) (by decide) = v.product.data
  mono : (sums 0 c).1 = v.gate.mono.tables
  finalSum : (sums 0 c).2 = v.gate.finalSum

theorem map (reg : v.Registered z c page) (i : Fin 1) :
    HayateRotationMap.Prefix (k := 0) (e := 0) (blind .prefixed c) v.product.data
      (v.backend.registry z.x) v.gate.mono (v.gate.finalSum i) i
      (c.statement.gate i) (c.handoff i) := by
  rw [← reg.prod,← reg.finalSum]
  exact HayatePrefixProduct.layout c (by decide) le_rfl i _
    (HayateRecognizeLookup.main i le_rfl (v.backend.address z.x) reg.read) v.gate.mono reg.mono.symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page)
    (pass : Passed (i := 2) v.role z channel (blind .prefixed c) a log) : c.main := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inr rfl) safe
  have hd := plain (v := v.product) (p := pool a 2 channel.word) (x := z.x) (u := u) hm
  intro i
  exact HayateRotation.prefixed (HayateRotationMap.prefixed (map reg i) (v.backend.address z.x)
    le_rfl base known) hd hs hl.1 (hl.2 i)
end Prefixed

namespace Switching
variable {v : Switching g} {z : KeyResult} {channel : Channel 0 39} {ver : Version}

structure Registered (v : Switching g) (z : KeyResult) (c : Statement 1)
    (page : Stream) (ver : Version) : Prop where
  read : Provided (switchingPlan ver 1 0) page 1 (v.backend.registry z.x).data.tasks
  input : HayatePackedSwitching.input (0 : Fin 1) (c.handoff 0) = v.input
  prod : HayatePackedSwitching.product ver (k := 0) (by decide) = v.product.data
  late : HayatePackedReader.extract c 0 = v.extract.tables

theorem map (reg : v.Registered z c page ver) (i : Fin 1) :
    HayateKeyMap.Layout (k := 0) (e := 0) (key ver c) v.product.data (v.backend.registry z.x)
      v.input v.extract i (c.statement.gate i) (c.handoff i) (c.outputs i) := by
  obtain rfl : i = 0 := by omega
  rw [← reg.prod,← reg.input]
  exact HayatePackedExtraction.layout (k := 0) (e := 0) ver (c.handoff 0) (c.outputs 0) (by decide) 0
    (c.statement.gate 0) _ ⟨ver,HayateRecognizeLookup.key (k := 1) (e := 0) 0 le_rfl
      (v.backend.address z.x) reg.read⟩ v.extract reg.late.symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page ver)
    (pass : Passed (i := 0) v.role z channel (key ver c) a log) : c.key := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inl rfl) safe
  have hd := plain (v := v.product) (p := pool a 0 channel.word) (x := z.x.2) (u := u) hm.2
  intro i
  exact HayateSwitch.recover (HayateKeyMap.registered (map reg i) (v.backend.address z.x)
    le_rfl base known) hd hs (hm.1 ()) hl
end Switching

variable {h : ℕ} {s : Switching h} {z : KeyResult} {sw : Channel 0 39}

theorem protocol16 {v : Fused g} {x : FusedResult} {rot : Channel 2 162}
    (good : Good liveRoots a) (safe : Safe log)
    (main : v.Registered x c page) (keyReg : s.Registered z c page .fused)
    (vr : Passed (i := 2) v.role x rot (blind .fused c) a log)
    (vs : Passed (i := 0) s.role z sw (key .fused c) a log) : integrity c :=
  finish (Fused.recover good safe main vr) (Switching.recover good safe keyReg vs)

theorem protocol17 {v : Prefixed g} {x : PrefixResult} {rot : Channel 2 156}
    (good : Good liveRoots a) (safe : Safe log)
    (main : v.Registered x c page) (keyReg : s.Registered z c page .prefixed)
    (vr : Passed (i := 2) v.role x rot (blind .prefixed c) a log)
    (vs : Passed (i := 0) s.role z sw (key .prefixed c) a log) : integrity c :=
  finish (Prefixed.recover good safe main vr) (Switching.recover good safe keyReg vs)

end Single
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
