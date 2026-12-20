module
public import FormalProof4FHE.HasteBoots.WhirMultiComplete

@[expose] public section
/-! The scheduler can inspect even the entire realized history. The
simultaneous estimate does not require a union over possible schedules. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiSchedule
open InputIndexedOracle MeasureTheory
open WhirMultiComplete (Job Registry registered invalid loss missing simultaneous)
open WhirMultiDomains (tapes)
open WhirMultiNative (good verifier)
open WhirMultiRegistration (Public install)
open WhirMultiHonest (Choice)
open WhirHonestNativeMaskProtocol (send)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestParentChecked (accepted)
open OracleProgram (Program)
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context) (j : Job) (p : Public) (s : Program Choice) (w : World)

/-- The shared sampling and mining evidence needed by the local implementation. -/
def prepared (h : good t j.x j.y p) :=
  WhirHonestNativeMaskBudget.Ready (install t p) j.x j.y p.2.2.1 p.2.2.2 c
    j.mem j.first j.second j.m j.tail j.u h w

def delivered :=
  let v := verifier t j.x j.y c j.mem j.first j.second j.m j.tail j.u p
  let d := value s w
  ∃ h : good t j.x j.y p, prepared t c j p w h ∧ ∃ q, send (install t p) j.x j.y p.2.2.1 p.2.2.2
    c j.mem j.first j.second j.m j.tail j.u h d.roots d.cursor d.vec w = some q ∧
    accepted v.profile v.parse 9 q w

theorem success (h : good t j.x j.y p) (small : cost s w ≤ 2^46)
    (outside : w ∉ loss t c j p s) : delivered t c j p s w := by
  unfold loss at outside
  rw [dite_eq_left h] at outside
  unfold delivered verifier
  rw [dite_eq_left h]
  dsimp only
  refine ⟨h,?_⟩
  by_contra bad
  exact outside ⟨small,bad⟩

variable {N R : ℕ} (jobs : Fin N → Job)
    (plan : Registry N → Fin R → Fin N → Program Choice)

def run (choose : World → Fin R → Fin N) (z : World) :=
  let tape := tapes z
  let reg := registered t c jobs tape.1
  ∀ r, let i := choose z r
       delivered t c (jobs i) (reg i) (plan reg r i) tape.2

theorem adaptive (budget : ∀ reg r i u, cost (plan reg r i) u ≤ 2^46) :
    law {z | invalid t c jobs (tapes z).1 ∨ ∃ choose, ¬ run t c jobs plan choose z} ≤
      (N : ENNReal) * (1 / 2^460) + R * ((N : ENNReal) * (1 / 2^128)) := by
  refine (measure_mono ?_).trans (simultaneous t c jobs plan)
  rintro z (fail | ⟨choose,bad⟩)
  · exact Or.inl fail
  by_contra clear
  apply bad
  intro r
  apply success
  · exact Classical.byContradiction fun h => clear (.inl ⟨choose z r,h⟩)
  · exact budget _ _ _ _
  · exact fun h => clear (.inr ⟨r,choose z r,h⟩)

set_option exponentiation.threshold 512 in
/-- A concrete lifetime guarantee, accounting for registration failures too. -/
theorem lifetime (budget : ∀ reg r i u, cost (plan reg r i) u ≤ 2^46)
    (inputs : N ≤ 2^16) (rounds : R ≤ 2^24) :
    law {z | invalid t c jobs (tapes z).1 ∨ ∃ choose, ¬ run t c jobs plan choose z} ≤
      1 / 2^87 := by
  refine (adaptive t c jobs plan budget).trans ?_
  have n : (N : ENNReal) ≤ 2^16 := by exact_mod_cast inputs
  have r : (R : ENNReal) ≤ 2^24 := by exact_mod_cast rounds
  refine (add_le_add (mul_le_mul_of_nonneg_right n bot_le)
    (mul_le_mul r (mul_le_mul_of_nonneg_right n bot_le) bot_le bot_le)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirMultiSchedule
