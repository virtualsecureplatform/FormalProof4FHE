module
public import FormalProof4FHE.HasteBoots.HayateSwitchSupplied

@[expose] public section
/-! On any feed supplying all the requested challenges, every
submission reaches rejection or a final cursor. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Supply
open HayateGoldSix (K)
open InputIndexedOracle (World law)
open MeasureTheory
open Plan
variable {p q : Plan K} {r : Route p} {w : World} {f : Feed}
open NativeFields (Goldilocks)
variable {H : Hash} {s : Cursor} {api : Backend} {coin : Sampler Response K}
    {style : Metadata}


def decided (o : Outcome) := o = .reject ∨ ∃ t, o = .done t

theorem draw {X : Type} [Fintype X] {u : Sampler Response X} {k : X → Cursor → Outcome}
    {xs : List Frame} (available : supplies f u) (next : ∀ x t, decided (k x t)) :
    decided (sample H f s xs u.read k) := by
  obtain ⟨x,eq⟩ := available (Cursor.feed H s xs).state
  simp only [sample,eq]
  exact next _ _

theorem initial {d : ℕ} {u : Sampler Response (Fin d → K)}
    {k : (Fin d → K) → Cursor → Outcome}
    (available : supplies f u) (next : ∀ x t, decided (k x t)) :
    decided (rows H f s d u k) := by
  cases d with
  | zero => exact next _ _
  | succ d => exact draw available next

theorem scalar {d : ℕ} {k : (Fin d → K) → K → Cursor → Outcome}
    {value : K} {polys : Fin d → Poly2 K}
    (available : supplies f coin) (next : ∀ γ y t, decided (k γ y t)) :
    decided (scalars H f coin d s value polys k) := by
  induction d generalizing s value with
  | zero => exact next _ _ _
  | succ d ih =>
    rw [scalars]
    exact draw available fun _ _ => ih (fun _ _ _ => next _ _ _)

theorem inspect {fmt : Format p} {root : Digest} {op : Sparse}
    {γ : Fin p.d → K} {ids : p.Draws} {k : (p.Col → K) → Cursor → Outcome}
    (next : ∀ x t, decided (k x t)) :
    decided (inspectColumns api fmt root op γ ids s k) := by
  rw [inspectColumns]
  split
  · exact Or.inl rfl
  exact next _ _

theorem body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p)
    (small : supplies f coin) (ok : ready f r c) :
    decided (verifyBody api f style coin r enc c pf fmt i v s) := by
  induction r generalizing i s with
  | last =>
    rw [verifyBody]
    apply draw ok.2.1
    intro ids t
    apply inspect
    intro y u
    split
    · exact Or.inr ⟨_,rfl⟩
    exact Or.inl rfl
  | @step p q l tail ih =>
    rw [verifyBody]
    exact draw (head ok.2).1 fun _ _ => draw ok.1.2.1 fun ids _ =>
      inspect fun _ _ => draw (ok.1.2.2 ids) fun _ _ => scalar small fun _ _ _ =>
        ih _ _ _ _ _ _ ok.2

theorem packet (pf : Packet r) (src : Source Response r) (fmt : r.Format Goldilocks)
    (rest : SetupTail) (role : Bool) (ok : allReady f src) :
    decided (pf.verify src fmt api f rest role) := by
  rw [Packet.verify,Packet.run]
  exact draw (head ok.2.2).1 fun _ _ => initial ok.2.1 fun _ _ =>
    body _ _ _ _ _ _ _ ok.1 ok.2.2

end Supply


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
