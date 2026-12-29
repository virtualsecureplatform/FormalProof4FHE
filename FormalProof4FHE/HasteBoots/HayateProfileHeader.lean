module
public import FormalProof4FHE.HasteBoots.HayateParameterBytes
public import FormalProof4FHE.HasteBoots.NativeGoldProfileParent
public import FormalProof4FHE.HasteBoots.HayateParent

@[expose] public section
/-!
# The trusted profile at the start of the parent

The parent starts with the typed prime and the four atomic schedule
declarations. The next frame carries the exact profile checked by
the verifier. This fixes both the profile identifier and the choice
of blowup on every extension of the same parent.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileHeader

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open TranscriptFrame (Frame encodeMany littleEndian)
open NativeTranscript (appendBytes absorb utf8)
open NativeGoldProfileParent (typedPrime atomicNtt atomicPhases atomicZero atomicColumns)
open HayateProfileBytes (app profile profileLabel)
open HayatePayload (message)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxRecDepth 21000
set_option maxHeartbeats 1550000

def phase (name : String) := message "classical challenge schedule" (utf8 name)

def header (p : Protocol16BlowupProfile) (d : Digest) : List Frame :=
  HayateParent.header app d ++
    [message "typed prime field" (littleEndian 16 NativeFields.goldilocksModulus),
     phase "atomic NTT row phase v2",phase "atomic joint projections v3",
     phase "atomic packed zerocheck v4",phase "atomic Brakedown columns v5",
     message profileLabel (profile p)]

def start (p : Protocol16BlowupProfile) (d : Digest) :=
  appendBytes (atomicColumns (typedPrime d)) (utf8 profileLabel) (profile p)

theorem frames (p : Protocol16BlowupProfile) (d : Digest) :
    (start p d).input = encodeMany (header p d) := by
  simp only [start,atomicColumns,atomicZero,atomicPhases,atomicNtt,typedPrime,appendBytes,
    NativeTranscript.new,absorb,header,HayateParent.header,message,phase,app,encodeMany,
    List.nil_append,List.append_assoc,List.append_nil,List.cons_append]

theorem original (p : Protocol16BlowupProfile) (d : Digest) : (start p d).profile = d := rfl

theorem profile_injective : Function.Injective profile := by
  intro p q eq
  have h := congrArg (List.take 7) eq
  cases p <;> cases q <;> first | rfl | revert h; decide +kernel

variable {p q : Protocol16BlowupProfile} {d e : Digest} {xs : List Frame}

theorem unique (a : header p d <+: xs) (b : header q e <+: xs) :
    p = q ∧ d = e := by
  obtain ⟨left,rfl⟩ := a
  obtain ⟨right,eq⟩ := b
  have one := congrArg (fun l : List Frame => (l[2]?).map Frame.message) eq
  have two := congrArg (fun l : List Frame => (l[8]?).map Frame.message) eq
  change some (List.ofFn e) = some (List.ofFn d) at one
  change some (profile q) = some (profile p) at two
  exact ⟨profile_injective (Option.some.inj two.symm),List.ofFn_injective (Option.some.inj one.symm)⟩

end FormalProof4FHE.HasteBoots.HayateProfileHeader
