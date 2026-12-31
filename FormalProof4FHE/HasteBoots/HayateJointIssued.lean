module
public import FormalProof4FHE.HasteBoots.HayateJointSeed
public import FormalProof4FHE.HasteBoots.HayateJointExtraction

@[expose] public section
/-! Specialize extraction to actual seed requests. The caller gives
the table directory and the child messages. The parser's result
follows from the verifier's slot checks and row layout. -/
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

open WhirTableSlots (Tables)
open HayatePayload (Stream)
open WhirProofBytes (Vec)
open Seed (stream pack result listOf layoutLabel)
open HayateSide (Memory)
open HayateConsistency (Log seen)

variable {i : Fin 6} {a : Setup} {q : Plan K} {tail : Route q} {dense t cap : ℕ}

def announced (dense : ℕ) (pre : Stream) (tables : Tables t) (fit : t < 2^64)
    (x : Vec HayateLeaves.Sextic) :=
  (HayatePayload.fields layoutLabel pre = [] ∧
    ∀ j, tables.rows j = if x.val.length = 11 then 1 else dense) ∨
  ∃ maps : Fin t → HayateDeferredBytes.Layout,
    HayatePayload.fields layoutLabel pre =
      [(NativePrefixCodec.fixed HayateDeferredBytes.layout t fit).encode maps] ∧
    ∀ j, (maps j).1.val = tables.rows j

structure Sent (dense : ℕ) (pf : Packet i tail) (tables : Tables t) (cap : ℕ) where
  pre : Stream
  fit : t < 2^64
  x : Vec HayateLeaves.Sextic
  v : Vec HayateLeaves.Sextic
  /-- Bincode writes the original u64 limbs. Only Tape.fields normalizes them. -/
  point : x.val.map value = List.ofFn pf.point
  values : v.val.map value = List.ofFn pf.targets
  checks : Directory.Checks tables cap
  assembled : result tables (Directory.valid _ checks) = ⟨pf.width.val+1,pf.layout⟩
  rows : announced dense pre tables fit x
  frames : ∀ f ∈ stream pre (pack tables fit x v), TranscriptFrame.Valid f
  input : pf.key = Seed.key pre (pack tables fit x v)

theorem Sent.parsed {pf : Packet i tail} {tables : Tables t}
    (h : Sent dense pf tables cap) : pf.parsed (Seed.parse dense) := by
  rw [Packet.parsed,h.input,← h.assembled]
  refine Seed.parse_key (Directory.valid _ h.checks) h.frames ?_
  rcases h.rows with ⟨absent,counts⟩ | ⟨maps,present,counts⟩
  · exact Seed.uniform absent counts
  · exact Seed.explicit maps present counts

def Packet.issued (dense : ℕ) (pf : Packet i tail) :=
  ∃ t cap, ∃ tables : Tables t, Nonempty (Sent dense pf tables cap)

theorem Packet.issued.parsed {pf : Packet i tail} (h : pf.issued dense) :
    pf.parsed (Seed.parse dense) := by
  obtain ⟨_,_,_,⟨u⟩⟩ := h
  exact u.parsed

def Opening.issued (dense : ℕ) : Opening a → Prop
  | .inl pf => pf.issued dense
  | .inr pf => pf.issued dense

theorem Opening.issued.parsed {pf : Opening a} (h : pf.issued dense) :
    pf.parsed (Seed.parse dense) := by
  cases pf with
  | inl u => exact Packet.issued.parsed (pf := u) h
  | inr u => exact Packet.issued.parsed (pf := u) h

theorem apply_extractor {X : Type} {enc : X ↪ Bytes} {rest : SetupTail}
    {names : Names} {log : Log X} {d : Memory X} {f : Coins}
    (h : extractsAll enc (Seed.parse dense) rest a f names log d) :
    ∃ free : d.CollisionFree, ∀ (api : Backend) (more : Coins) (pf : Opening a) (s : Cursor),
      pf.issued dense → pf.verify api ⟨f,more⟩ rest = .done s →
      names = s.names → Covers enc log api.hash s →
      pf.found api ⟨f,more⟩ (frozen enc rest d free) := by
  obtain ⟨free,all⟩ := h
  exact ⟨free,fun api more pf s key run eq calls =>
    all api more pf ⟨key.parsed,s,run,eq,calls⟩⟩

end Verifier

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
