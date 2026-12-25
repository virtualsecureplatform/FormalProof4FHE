module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkLow

@[expose] public section
/-! Distinguish the oracle-only game from an explicit proof transmission.
The latter charges the sender one unit per 64-bit coefficient word in
the final polynomial, omitting all other communication and local arithmetic. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkOutput
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestParentChecked (initial accepted decodeAccepted)
open WhirHonestStreamEightyPublic (correct)
open WhirHonestStreamProfile (Profile)
open WhirHonestStreamDesign (Request)
open WhirHonestWorkChecked (forged)
open WhirMultiProof (array array_len raw raw_len)
noncomputable section

/-- Just the coefficient payload, excluding lengths, framing and openings. -/
def payload {k : ℕ} (v : WhirForkVerifier.Wire k) :=
  array (array raw) v.proof.final.poly

def words {k : ℕ} (v : WhirForkVerifier.Wire k) := (payload v).length / 8

theorem size {k : ℕ} (v : WhirForkVerifier.Wire k) : words v = 256 := by
  unfold words payload
  rw [array_len _ (fun x => array_len raw raw_len x)]

variable (r : Profile) (parse : Input → Option WhirPbsCase.Request)
    {X : Type} (p : Program X) (route : X → Request)

/-- The pure command bound includes a one-command floor for zero-query submissions. -/
theorem commands (hn : r.n ≤ 2^22) (Q : ℕ) :
    law (forged r parse 9 p route Q) ≤ ((max Q 1 : ℕ) : ENNReal) / 2^128 := by
  refine (measure_mono ?_).trans (WhirHonestWorkLow.work r parse p route hn _ (le_max_right Q 1))
  exact fun _ h => ⟨h.1.trans (le_max_left _ _),h.2⟩

def sent (W : ℕ) : Set World := {w |
  let a := route (value p w)
  accepted r parse 9 a w ∧ ¬ correct a.table ∧
  ∃ b v, value (initial r 9 a) w = some (b,v) ∧ cost p w + words v ≤ W}

/-- Every accepted submission is counted at exactly the shifted budget. -/
theorem same (Q : ℕ) : sent r parse p route (Q + 256) = forged r parse 9 p route Q := by
  ext w
  constructor
  · rintro ⟨hit,no,b,v,_,le⟩
    rw [size] at le
    exact ⟨Nat.le_of_add_le_add_right le,hit,no⟩
  · rintro ⟨small,hit,no⟩
    obtain ⟨b,v,_,start,_⟩ := decodeAccepted r parse 9 _ w hit
    exact ⟨hit,no,b,v,start,by rw [size]; exact Nat.add_le_add_right small _⟩

theorem work (hn : r.n ≤ 2^22) (W : ℕ) :
    law (sent r parse p route W) ≤ (W : ENNReal) / 2^128 := by
  by_cases lo : 256 ≤ W
  · obtain ⟨Q,rfl⟩ := Nat.exists_eq_add_of_le lo
    rw [Nat.add_comm 256 Q,same]
    refine (commands r parse p route hn Q).trans ?_
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
  · have none : sent r parse p route W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro u ⟨_,_,_,v,_,le⟩
      rw [size] at le
      omega
    rw [none,measure_empty]
    exact zero_le

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkOutput
