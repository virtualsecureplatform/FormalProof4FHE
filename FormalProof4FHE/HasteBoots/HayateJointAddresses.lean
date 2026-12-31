module
public import FormalProof4FHE.HasteBoots.HayateJointDomains
public import FormalProof4FHE.HasteBoots.HayateSwitchByteKeys

@[expose] public section
/-! Partition all bounded byte strings. The projected seed is a
64-byte digest even though it is requested with a framed challenge.
Identify it by the final frame, prior to all algebraic test lookups. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire (Bytes)
open Wire.Registry (shakeInput)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame Valid encodeMany decodeAll)
open HayateWire (contents)
open NativeTranscript (utf8)
open Wire.Replay.Single (Other)
open HayateDesign (Setup)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace ByteOracle
variable {L : ℕ}

def framed (x : Bytes) :=
  HayateDomains.challenge x ∧ ((decodeAll x).getD []).getLast? ≠ some Seed.requestFrame

def mark (x : Other L) := framed (contents x.val)
abbrev Outer (L : ℕ) := {x : Other L // mark x}
abbrev Hash (L : ℕ) := {x : Other L // ¬mark x}
abbrev Address (L : ℕ) := Experiment.Address (Outer L) ⊕ Hash L

def index (L : ℕ) : Address L ≃ Wire.Replay.Single.Key L :=
  (Equiv.sumAssoc Digest (Outer L) (Hash L)).trans
    ((Equiv.sumCongr (Equiv.refl Digest) (Equiv.sumCompl mark)).trans
      (Wire.Replay.Single.index L))

def bytes (L : ℕ) : Address L ↪ Bytes :=
  (index L).toEmbedding.trans ⟨contents,HayateFramed.uniqueBytes⟩

def enc (L : ℕ) : Hash L ↪ Bytes :=
  ⟨fun i => bytes L (.inr i),fun _ _ h => Sum.inr.inj ((bytes L).injective h)⟩

def outer (L : ℕ) : Outer L ↪ Bytes :=
  ⟨fun i => bytes L (.inl (.inr i)),fun _ _ h => Sum.inr.inj (Sum.inl.inj ((bytes L).injective h))⟩

theorem projected (d : Digest) : bytes L (.inl (.inl d)) = shakeInput d :=
  Wire.Replay.Single.left d

theorem covers (x : Bytes) : (∃ i, bytes L i = x) ↔ x.length ≤ 2^27+L := by
  constructor
  · rintro ⟨i,rfl⟩
    change (List.ofFn (index L i).2).length ≤ _
    rw [List.length_ofFn]
    exact Nat.le_of_lt_succ (index L i).1.isLt
  intro h
  let w := HayateByteDomain.bounded x h
  refine ⟨(index L).symm w,?_⟩
  change contents (index L ((index L).symm w)) = x
  rw [Equiv.apply_symm_apply]
  exact List.ofFn_get _

theorem no_draw {x : Bytes} (h : framed x) (d : Digest) : x ≠ shakeInput d := by
  intro e
  have head := h.1.1
  rw [e] at head
  exact (by decide +kernel : (utf8 "hayate/prs/draw/v1").head? ≠ some 0) head

theorem on_outer (x : Bytes) :
    (∃ i, outer L i = x) ↔ x.length ≤ 2^27+L ∧ framed x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(covers _).mp ⟨.inl (.inr i),rfl⟩,i.property⟩
  rintro ⟨h,m⟩
  obtain ⟨w,e⟩ := Wire.Replay.Single.on_right x h (no_draw m)
  exact ⟨⟨w,show framed (Wire.Replay.Single.enc L w) by rwa [e]⟩,e⟩

theorem on_hash (x : Bytes) :
    (∃ i, enc L i = x) ↔ x.length ≤ 2^27+L ∧ ¬framed x ∧ ∀ d, x ≠ shakeInput d := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(covers _).mp ⟨.inr i,rfl⟩,i.property,i.val.property⟩
  rintro ⟨h,m,n⟩
  obtain ⟨w,e⟩ := Wire.Replay.Single.on_right x h n
  exact ⟨⟨w,show ¬framed (Wire.Replay.Single.enc L w) by rwa [e]⟩,e⟩

instance : Nonempty (Hash L) := by
  obtain ⟨i,_⟩ := (on_hash (L := L) []).mpr ⟨Nat.zero_le _,(fun h => by cases h.1.1),
    fun _ h => by have := congrArg List.length h; simp [shakeInput] at this⟩
  exact ⟨i⟩

theorem frame_ne (xs : List Frame) (d : Digest) : encodeMany xs ≠ shakeInput d := by
  cases xs with
  | nil => intro h; have := congrArg List.length h; simp [encodeMany,shakeInput] at this
  | cons x xs =>
    have first : (shakeInput d).head? = some 104 := rfl
    intro h
    rw [← h] at first
    have eq := congrArg (Option.map Fin.val) first
    change some x.kind.val = some 104 at eq
    have := Option.some.inj eq
    omega

theorem seed (pre : HayatePayload.Stream) (u : Seed.Payload)
    (ok : ∀ t ∈ Seed.stream pre u, TranscriptFrame.Valid t)
    (len : (Seed.key pre u).length ≤ 2^27+L) : ∃ i, enc L i = Seed.key pre u := by
  apply (on_hash _).mpr
  refine ⟨len,fun h => h.2 ?_,frame_ne _⟩
  rw [Seed.key,TranscriptFrame.decodeAll_encodeMany _ ok]
  simp [Seed.stream]

theorem issued {i : Fin 6} {q : Plan K} {tail : Route q} {pf : Verifier.Packet i tail}
    {dense : ℕ} (ok : pf.issued dense) (len : pf.key.length ≤ 2^27+L) :
    ∃ t, enc L t = pf.key := by
  obtain ⟨_,_,_,⟨u⟩⟩ := ok
  rw [u.input] at len ⊢
  exact seed _ _ u.frames len

end ByteOracle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
