module
public import FormalProof4FHE.HasteBoots.HayateSwitchLedger

@[expose] public section
/-! Explicit joint search, collision, terminal-log and setup costs. Charge the
setup once, even when the computation chooses the statement in superposition. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}
open HayateQueryCosts (mult)

def searchCost (q : ℕ) := 25 * (mult q * (1 / (2:ℝ)^266) + 1 / (2:ℝ)^178)

def charge (q : ℕ) := searchCost q + 1 / (2:ℝ)^310 + overhead

theorem increasing : Monotone charge := by
  intro i j le
  unfold charge searchCost mult
  gcongr

theorem ordinary (hq : q ≤ 2^64+2^40) :
    6 / (2:ℝ)^268 + charge q ≤ 1 / (2:ℝ)^131 := by
  exact (add_le_add_right (increasing hq) _).trans (by norm_num [charge,searchCost,mult,overhead])

theorem double (hq : q ≤ 2 * (2^64+2^40)) :
    6 / (2:ℝ)^268 + charge q ≤ 1 / (2:ℝ)^129 := by
  exact (add_le_add_right (increasing hq) _).trans (by norm_num [charge,searchCost,mult,overhead])

theorem average {T : Type} [Fintype T] [Nonempty T] {P : T → Prop}
    (small : setupBound P) {ε : ℝ} (pos : 0 ≤ ε) (risk : T → ℝ)
    (total : ∀ t, risk t ≤ 1) (good : ∀ t, P t → risk t ≤ ε) :
    mean risk ≤ 6 / (2:ℝ)^268 + ε := by
  let miss := fun t => if t ∈ exceptions P then (1:ℝ) else 0
  have le (t) : risk t ≤ miss t + ε := by
    by_cases h : t ∈ exceptions P
    · simpa [miss,h] using (total t).trans (le_add_of_nonneg_right pos)
    · have ht : P t := Classical.byContradiction fun bad => h (mem_filter.mpr ⟨mem_univ _,bad⟩)
      simpa [miss,h] using good t ht
  refine (HayateAverage.mono le).trans ?_
  rw [HayateAverage.add,HayateAverage.const]
  refine add_le_add_left ?_ _
  simp only [mean,miss,sum_boole,filter_mem_eq_inter,univ_inter]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast small


variable [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

abbrev Joint (X B : Type) [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] :=
  HayateTwoOracles.Program Digest Response X B

theorem unit (p : Joint X B) (event : Coins → HayatePurification.Hash X → Visible X B → Prop) :
    chance p q event ≤ 1 := by
  apply HayateAverage.le
  intro f
  have h := p.unit_mass f q
  rw [HayatePurification.mass_eq] at h
  exact (HayateAverage.mono (fun h => HayateWave.lighter (event f h) _)).trans h

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
