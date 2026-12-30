module
public import FormalProof4FHE.HasteBoots.HayateSwitchNested

@[expose] public section
/-! Twenty frames suffice for switching and forty-eight for rotation. Each
earlier requested address is a prefix of a later one in the same replay. -/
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
variable {Y S X : Type} [Fintype Y] [Fintype X] [Nonempty X]
    {b : Registry} {s : Finset Digest} {role : Bool} {prev : S → List Frame} {l : ℕ}
open HayateGoldSix HayateDesign NativeFields

namespace Retained

variable {d : ℕ} {p : Plan K}
theorem opening {r : Route p} (all : FitsAll r) (src : Source Y r) (y : p.Columns)
    (w : p.Message) (v : Bits p.d → K) (fail : p.Points → p.Replies → Prop)
    (prev : Metadata → List Frame) :
    Retained b s role prev (openingCode b src y w v fail) (openingCode (b.cut s) src y w v fail)
      (3+span r) := by
  rw [show 3+span r = 1+(1+(1+span r)) by omega]
  unfold openingCode
  refine draw _ _ le_rfl fun z => ?_
  refine send (Preserved.copy _ (fun _ _ => le_rfl)) fun a => ?_
  refine failure _ ?_
  exact rows _ _ _ _ _ fun _ _ => route _ all _ _ _ _

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

theorem choice {r : Route (plan (E := K) g a i)} (all : FitsAll r)
    (seeded : b.has (setupInput role (b.rest role))) (src : Source Response r) :
    Retained b s role (fun _ => []) (choiceCode b role src) (choiceCode (b.cut s) role src)
      (6+span r) := by
  rw [show 6+span r = 3+(3+span r) by omega]
  unfold choiceCode
  exact send (Registry.header_preserved seeded _ _ _) fun _ => opening all _ _ _ _ _ _


def maxFrames (role : Bool) := if role then 48 else 20

theorem branch_retained (g : Fin 6 → Goldilocks) (a : Setup)
    (seeded : b.has (setupInput role (b.rest role))) :
    Retained b s role (fun _ => []) (branchCode b g a role) (branchCode (b.cut s) g a role)
      (maxFrames role) := by
  have fits := Registry.fit g a
  cases role with
  | false => exact choice (r := switching g a) ⟨fits 0,fits 1⟩ seeded (switchSource g a)
  | true => exact choice (r := rotation g a) ⟨fits 2,fits 3,fits 4,fits 5⟩ seeded (rotateSource g a)

theorem max_le (role : Bool) : maxFrames role ≤ 256 := by cases role <;> decide

end Retained

theorem Registry.Recorded.seeded {xs : List Frame} (h : b.Recorded role xs) :
    b.has (setupInput role (b.rest role)) := by
  induction h with
  | start seen => exact seen
  | next _ _ _ ih => exact ih
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
