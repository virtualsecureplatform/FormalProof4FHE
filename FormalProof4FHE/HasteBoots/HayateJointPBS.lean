module
public import FormalProof4FHE.HasteBoots.HayateJointLayouts

@[expose] public section
/-! For every gate recover the actual blind rotation, key switch
and output extraction. Registration checks public data and lookup jobs.
All gates of a role use one matrix, selected by its joint opening. -/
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
open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)
open HayateLocations (Version)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayatePayload (Stream)
open HayatePackedReader (gate sums extract)
open HayatePackedCertificates (blind key)

variable {a : Setup} {log : Log} {b : HayateNative.Batch}

variable {c : Statement b.gates} {page : Stream}

namespace Fused
variable {v : Fused b g} {z : FusedResult b} {channel : Channel 2 b.rows16}

structure Registered (v : Fused b g) (z : FusedResult b) (c : Statement b.gates)
    (page : Stream) : Prop where
  read : Provided (rotationPlan .fused b.gates b.bits) page 0 (v.backend.registry z.x).data.tasks
  prod : HayatePackedRotation.product .fused b.size = v.shared.data
  late : ∀ i, (gate c i).1 = (v.gates i).residual ∧ (gate c i).2 = (v.gates i).mono.tables

theorem map (reg : v.Registered z c page) (i : Fin b.gates) :
    HayateRotationMap.Fused (blind .fused c) v.shared.data (v.backend.registry z.x)
      (v.gates i) i (c.statement.gate i) (c.handoff i) := by
  rw [← reg.prod]
  exact HayatePackedFused.layout (c.statement.gate i) b.size i (c.handoff i) _
    (HayateRecognizeLookup.main i b.fits (v.backend.address z.x) reg.read)
    (v.gates i) (reg.late i).1.symm (reg.late i).2.symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page)
    (pass : Passed (i := 2) v.role z channel (blind .fused c) a log) : c.main := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inr rfl) safe
  intro i
  exact HayateRotation.fused (HayateRotationMap.fused (map reg i) (v.backend.address z.x)
    b.fits base known) hm hs (hl i).1 (hl i).2
end Fused

namespace Prefixed
variable {v : Prefixed b g} {z : PrefixResult b} {channel : Channel 2 b.rows17}

structure Registered (v : Prefixed b g) (z : PrefixResult b) (c : Statement b.gates)
    (page : Stream) : Prop where
  read : Provided (rotationPlan .prefixed b.gates b.bits) page 0 (v.backend.registry z.x).data.tasks
  prod : HayatePackedRotation.product .prefixed b.size = v.shared.data
  mono : (sums b.bits c).1 = v.extra.mono.tables
  finalSum : (sums b.bits c).2 = v.extra.finalSum

theorem map (reg : v.Registered z c page) (i : Fin b.gates) :
    HayateRotationMap.Prefix (blind .prefixed c) v.shared.data (v.backend.registry z.x)
      v.extra.mono (v.extra.finalSum i) i (c.statement.gate i) (c.handoff i) := by
  rw [← reg.prod,← reg.finalSum]
  exact HayatePrefixProduct.layout c b.size b.fits i _
    (HayateRecognizeLookup.main i b.fits (v.backend.address z.x) reg.read)
    v.extra.mono reg.mono.symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page)
    (pass : Passed (i := 2) v.role z channel (blind .prefixed c) a log) : c.main := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inr rfl) safe
  intro i
  exact HayateRotation.prefixed (HayateRotationMap.prefixed (map reg i) (v.backend.address z.x)
    b.fits base known) hm hs hl.1 (hl.2 i)
end Prefixed

namespace Switching
variable {v : Switching b g} {z : KeyResult b} {channel : Channel 0 b.keyRows} {ver : Version}

structure Registered (v : Switching b g) (z : KeyResult b) (c : Statement b.gates)
    (page : Stream) (ver : Version) : Prop where
  read : Provided (switchingPlan ver b.gates b.bits) page 1 (v.backend.registry z.x).data.tasks
  input : (fun i => HayatePackedSwitching.input i (c.handoff i)) = v.input
  prod : HayatePackedSwitching.product ver b.size = v.shared.data
  late : ∀ i, HayatePackedReader.extract c i = (v.extracts i).tables

theorem map (reg : v.Registered z c page ver) (i : Fin b.gates) :
    HayateKeyMap.Layout (key ver c) v.shared.data (v.backend.registry z.x)
      (v.input i) (v.extracts i) i (c.statement.gate i) (c.handoff i) (c.outputs i) := by
  rw [← reg.prod,← reg.input]
  exact HayatePackedExtraction.layout ver (c.handoff i) (c.outputs i) b.size i (c.statement.gate i) _
    ⟨ver,HayateRecognizeLookup.key i b.fits (v.backend.address z.x) reg.read⟩
    (v.extracts i) (reg.late i).symm

theorem recover (good : Good liveRoots a) (safe : Safe log)
    (reg : v.Registered z c page ver)
    (pass : Passed (i := 0) v.role z channel (key ver c) a log) : c.key := by
  obtain ⟨u,base,known,hm,hs,hl⟩ := pass.witness good (Or.inl rfl) safe
  intro i
  exact HayateSwitch.recover (HayateKeyMap.registered (map reg i) (v.backend.address z.x)
    b.fits base known) hm.2 hs (hm.1 i ()) (hl i)
end Switching

def integrity {k : ℕ} (c : Statement k) := c.faithful ∧ c.correct ∧ c.extracted

theorem finish {k : ℕ} {c : Statement k} (rot : c.main) (sw : c.key) : integrity c :=
  ⟨c.faithful_of rot sw,c.finish rot sw⟩

variable {h : ℕ} {s : Switching b h} {z : KeyResult b} {sw : Channel 0 b.keyRows}

theorem protocol16 {v : Fused b g} {x : FusedResult b} {rot : Channel 2 b.rows16}
    (good : Good liveRoots a) (safe : Safe log)
    (main : v.Registered x c page) (keyReg : s.Registered z c page .fused)
    (vr : Passed (i := 2) v.role x rot (blind .fused c) a log)
    (vs : Passed (i := 0) s.role z sw (key .fused c) a log) : integrity c :=
  finish (Fused.recover good safe main vr) (Switching.recover good safe keyReg vs)

theorem protocol17 {v : Prefixed b g} {x : PrefixResult b} {rot : Channel 2 b.rows17}
    (good : Good liveRoots a) (safe : Safe log)
    (main : v.Registered x c page) (keyReg : s.Registered z c page .prefixed)
    (vr : Passed (i := 2) v.role x rot (blind .prefixed c) a log)
    (vs : Passed (i := 0) s.role z sw (key .prefixed c) a log) : integrity c :=
  finish (Prefixed.recover good safe main vr) (Switching.recover good safe keyReg vs)

end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
