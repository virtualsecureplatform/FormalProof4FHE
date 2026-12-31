module
public import FormalProof4FHE.HasteBoots.HayateJointOpening
public import FormalProof4FHE.HasteBoots.HayateSwitchPQ

@[expose] public section
/-! Both roles and the row count can be selected after observing the
public setup. The joint challenges consume one vector draw for all rows.
The shorter response handles up to 246 rows. A larger prefix also
covers four-gate deployments without truncating any row challenges. -/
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

def program (f : Family Y a bound) : Script Y :=
  .send fun rotate : Bool =>
  .send fun w : Fin bound =>
    if rotate then opening f.main (f.draw w) else opening f.key (f.draw w)

theorem protected_program (f : Family Y a bound) (ok : Good liveRoots a) :
    Dialogue.Protected 23 (program f) := by
  have laws := both_legal liveRoots a order HayateGoldSix.basis ok
  rintro ⟨role,w,play⟩
  have width : w.val + 1 ≤ 1024 := w.isLt.trans_le f.cap
  cases role with
  | false => exact extend_bound (opening_bound f.key (f.draw w) ok laws.1 width play) (show 9 ≤ 23 by decide)
  | true => exact opening_bound f.main (f.draw w) ok laws.2 width play

theorem random_setup (f : ∀ a : Setup, Family Y a bound) :
    setupBound (fun a => Dialogue.Protected 23 (program (f a))) :=
  setup_mono (checked_setup liveRoots liveHalf) fun a => protected_program (f a)

def standard (a : Setup) : Family Response a 246 where
  cap := by decide
  key := switchSource liveRoots a
  main := rotateSource liveRoots a
  draw w := fieldSampler (by omega) (Equiv.refl _)

def widen {X : Type} [Fintype X] (s : Sampler Response X) :
    Sampler (RawNoPow 8192) X where
  read v := s.read (HayateQuantumFold.firstBytes (by decide) v)
  lift event inst small := by
    let P := fun y => (s.read y).elim True event
    have h : HayateTape.fraction P ≤ 1 / (2:ℝ)^266 := by
      unfold P
      rw [fraction_eq, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast s.lift event small
    rw [← HayateQuantumFold.prefix_law (by decide : 1536 ≤ 8192) P] at h
    unfold P at h
    rw [fraction_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at h
    exact_mod_cast h

def wideChannel (a : Setup) (i : Fin 6) :
    Channel (RawNoPow 8192) (plan (E := Ext) liveRoots a i) :=
  let c := channel liveRoots a i
  ⟨widen c.points,widen c.ids,fun ids => widen (c.coeff ids)⟩

def wide (a : Setup) : Family (RawNoPow 8192) a 1024 where
  cap := le_rfl
  key :=
    let f := switchSource liveRoots a
    ⟨widen f.coin,widen f.head,f.short,wideChannel a 0,wideChannel a 1⟩
  main :=
    let f := rotateSource liveRoots a
    ⟨widen f.coin,widen f.head,f.short,wideChannel a 2,wideChannel a 3,
      wideChannel a 4,wideChannel a 5⟩
  draw w := fieldSampler (by omega) (Equiv.refl _)

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
