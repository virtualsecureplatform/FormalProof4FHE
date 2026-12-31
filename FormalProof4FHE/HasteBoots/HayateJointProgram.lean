module
public import FormalProof4FHE.HasteBoots.HayateJointOpening
public import FormalProof4FHE.HasteBoots.HayateSwitchPQ

@[expose] public section
/-! Both roles and the row count can be selected after observing the
public setup. The joint challenges consume one vector draw for all rows.
The common prefix covers up to 1024 rows, including the four-gate
profiles, without truncating row challenges. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign PublicCoin WhirNoPowQueries HayateFiatShamir
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

structure Family (Y : Type) [Fintype Y] (a : Setup) (bound : ℕ) where
  cap : bound ≤ 1024
  key : Source Y (switching (E := Ext) liveRoots a)
  main : Source Y (rotation (E := Ext) liveRoots a)
  draw : ∀ w : Fin bound, Sampler Y (Scales (w.val+1) Ext)

variable {Y : Type} [Fintype Y] {a : Setup} {bound : ℕ} [NeZero bound]

abbrev Selected (i : Fin 6) (bound : ℕ) := Σ w : Fin bound, Claim i (w.val+1)

def selected {i : Fin 6} {s : Route (plan (E := Ext) liveRoots a i)}
    (f : Family Y a bound) (src : Source Y s) : Script Y :=
  .send fun u : Selected i bound => atClaim src (f.draw u.1) u.2

def branch (f : Family Y a bound) (role : Bool) : Script Y :=
  if role then selected f f.main else selected f f.key

def program (f : Family Y a bound) : Script Y := .send (branch f)

theorem selected_bound {i : Fin 6} {s : Route (plan (E := Ext) liveRoots a i)}
    (f : Family Y a bound) (src : Source Y s) (ok : Good liveRoots a)
    (legal : s.Legal (2^268)) : Dialogue.Protected (s.cost + 2) (selected f src) := by
  rintro ⟨⟨w,c⟩,play⟩
  exact opening_bound src (f.draw w) ok legal (w.isLt.trans_le f.cap) ⟨c,play⟩

theorem protected_program (f : Family Y a bound) (ok : Good liveRoots a) :
    Dialogue.Protected 23 (program f) := by
  have laws := both_legal liveRoots a order HayateGoldSix.basis ok
  rintro ⟨role,play⟩
  cases role with
  | false => exact extend_bound (selected_bound f f.key ok laws.1 play) (show 9 ≤ 23 by decide)
  | true => exact selected_bound f f.main ok laws.2 play

theorem random_setup (f : ∀ a : Setup, Family Y a bound) :
    setupBound (fun a => Dialogue.Protected 23 (program (f a))) :=
  setup_mono (checked_setup liveRoots liveHalf) fun a => protected_program (f a)

def standard (a : Setup) : Family Response a 1024 where
  cap := by decide
  key := switchSource liveRoots a
  main := rotateSource liveRoots a
  draw w := fieldSampler (by unfold responseWords; omega) (Equiv.refl _)

abbrev wide := standard

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
