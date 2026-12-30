module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainGeometry

@[expose] public section
/-! Check the live state at each full folding round of the six WHIR schedules. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)
variable (table : Lookup) (verify : Checked) (i : Fin 6)


def levels (r : ℕ) : Material.Frame :=
  let beta := (stage i).rate.log2
  ⟨84,[(3,.word 1),(4,.word 5),(5,.word 5),(6,.word 4),(62,Material.base (liveRoots i)),
    (78,.word beta),(81,.custom (.counts (List.replicate r 5))),
    (82,.custom (.counts (List.replicate r 3))),(83,.custom (.counts (List.replicate r 1))),
    (84,.word ((stage i).K.log2 - 5*r)),(85,.word (beta+2*r)),(86,.word (bits i-3*r))],()⟩

def beforePick (r : ℕ) : Material.Frame :=
  ⟨110,(107,.word 5)::(levels i r).live,()⟩

def beforePush (r : ℕ) : Material.Frame :=
  ⟨124,(111,.word 5)::(127,.word 1)::(levels i r).live,()⟩

def done : Material.Frame := ⟨96,[(62,Material.base (liveRoots i))],()⟩

theorem init_levels :
    Code.Path (scheduleVM table verify) Code.whirFirst (computed i) 8 (levels i 0) := by
  fin_cases i <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def selected (r : ℕ) : Material.Frame :=
  ⟨112,(115,.word 5)::(levels i r).live,()⟩

def chosen (r : ℕ) := min 5 (((stage i).K.log2 - 5*r + 2^64 - 4) % 2^64)

theorem select_step (r : ℕ) (h : chosen i r = 5) :
    Code.Path (scheduleVM table verify) Code.whirFirst (beforePick i r) 1
      (selected i r) := by
  intro b
  let e := beforePick i r
  let vm := scheduleVM table verify
  let m := e.before vm Code.whirFirst b 0
  have step : vm.run Code.whirFirst (e.start b) 1 =
      Code.resume 115 112 (some (.word (chosen i r),m)) := rfl
  rw [step,h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first_pick (h : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    Code.Path (scheduleVM table verify) Code.whirFirst (levels i 0) 18
      (beforePush i 0) := by
  refine Code.Path.trans (f := beforePick i 0) (n := 11) (k := 7) ?_ ?_
  · rcases h with rfl|rfl|rfl|rfl <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · refine Code.Path.trans (f := selected i 0) (n := 1) (k := 6) ?_ ?_
    · apply select_step
      rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
    rcases h with rfl|rfl|rfl|rfl <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first_full (h : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    Code.Path (scheduleVM table verify) Code.whirFirst (levels i 0) 28
      (levels i 1) := by
  refine Code.Path.trans (f := beforePush i 0) (n := 18) (k := 10) ?_ ?_
  · exact first_pick table verify i h
  · rcases h with rfl|rfl|rfl|rfl <;> intro b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem second_full :
    Code.Path (scheduleVM table verify) Code.whirFirst (levels 2 1) 28 (levels 2 2) := by
  refine Code.Path.trans (f := beforePush 2 1) (n := 18) (k := 10) ?_ ?_
  · refine Code.Path.trans (f := beforePick 2 1) (n := 9) (k := 9) ?_ ?_
    · intro b
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · refine (select_step table verify 2 1 (by decide +kernel)).trans (k := 8) ?_
      intro b
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def fullRounds : Fin 6 → ℕ := ![1,0,2,1,1,0]

theorem last_round :
    Code.Path (scheduleVM table verify) Code.whirFirst (levels i (fullRounds i)) 32 (done i) := by
  fin_cases i <;> intro b <;> exact ⟨rfl,rfl,rfl,trivial⟩

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
