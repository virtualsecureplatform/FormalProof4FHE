module
public import FormalProof4FHE.HasteBoots.HayateJointCertified

@[expose] public section
/-! Decoded joint openings at both deployed dimensions. The challenge
names are determined by the actual execution, including every recursive
opening. Parsing the BatchFold seed is checked separately. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open HayateGoldSix (K)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace Verifier

def mainTail (a : Setup) : Route (P a 3) :=
  .step (rowMajor _ (P a 4) rfl) (.step (rowMajor _ (P a 5) rfl) (.last _))

abbrev Key (a : Setup) := Packet 0 (.last (P a 1))
abbrev Main (a : Setup) := Packet 2 (mainTail a)
abbrev Opening (a : Setup) := Key a ⊕ Main a

namespace Opening
variable {a : Setup} {parse : Parse} {api : Backend} {f : Feed} {b : Registry} {names : Names}

def parsed (parse : Parse) : Opening a → Prop
  | .inl pf => pf.parsed parse
  | .inr pf => pf.parsed parse

def verify (api : Backend) (f : Feed) (rest : SetupTail) : Opening a → Outcome
  | .inl pf => pf.verify (switchSource liveRoots a) (keyFormat liveRoots a) api f rest false
  | .inr pf => pf.verify (rotateSource liveRoots a) (mainFormat liveRoots a) api f rest true

def found (api : Backend) (f : Feed) (b : Registry) : Opening a → Prop
  | .inl pf => pf.found (switchSource liveRoots a) api f false b
  | .inr pf => pf.found (rotateSource liveRoots a) api f true b

theorem sound {pf : Opening a} (key : pf.parsed parse)
    (h : Report b api.hash names (pf.verify api f b.rest))
    (missing : ¬pf.found api f b) : ReplayJoint.charged parse a b f.first names := by
  unfold Opening at pf
  cases pf with
  | inl t =>
    obtain ⟨seed,run⟩ := t.choice (switchSource liveRoots a) (keyFormat liveRoots a)
      api f false (b := b) key h missing
    exact Verifier.charge (style := t.style api.hash) (role := false) seed run
  | inr t =>
    obtain ⟨seed,run⟩ := t.choice (rotateSource liveRoots a) (mainFormat liveRoots a)
      api f true (b := b) key h missing
    exact Verifier.charge (style := t.style api.hash) (role := true) seed run

open HayateSide (Memory)
open HayateConsistency (Log seen)

variable {X : Type}

def accepted (enc : X ↪ Bytes) (parse : Parse) (rest : SetupTail) (names : Names) (log : Log X)
    (api : Backend) (f : Feed) (pf : Opening a) :=
  pf.parsed parse ∧ ∃ s, pf.verify api f rest = .done s ∧ names = s.names ∧ Covers enc log api.hash s

theorem accepted.or_charge {enc : X ↪ Bytes} {rest : SetupTail} {log : Log X} {d : Memory X}
    {pf : Opening a} (pass : pf.accepted enc parse rest names log api f)
    (recorded : seen log d) (free : d.CollisionFree) :
    pf.found api f (frozen enc rest d free) ∨
    ReplayJoint.charged parse a (frozen enc rest d free) f.first names := by
  refine or_iff_not_imp_left.mpr fun miss => sound pass.1 ?_ miss
  obtain ⟨_,s,h,rfl,calls⟩ := pass
  change Report _ _ _ (pf.verify api f rest)
  rw [h]
  exact calls.backed recorded free

end Opening
end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
