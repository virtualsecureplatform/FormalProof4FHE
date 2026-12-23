module
public import FormalProof4FHE.TFHE.PBSOffsetChain
public import FormalProof4FHE.TFHE.PBSRampTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Screen
open Triple.Dormant
variable (t : Twiddles) (d : ℕ)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op)
local notation "F" => fun b => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d b))

/-- A *joint* budget of one failure unit, for use even when the
surrounding circuit has many more gates. -/
def single (os : List Op) :=
  decide (os.length ≤ 2505) || (decide (os.length ≤ 5297) && Accept.consecutive os) ||
    decide (os.length ≤ 5290 ∧ Accept.branches os ≤ 1994)

def covers (n : ℕ) (os : List Op) := single os || single (Cone.distinct n os)

def paid (n : ℕ) (os : List Op) (o : Op) :=
  covers n (o::os) || covers n (Cone.schedule n os o)

theorem one (hd : 42 ≤ d) (hu : d ≤ 76) (h : single os) :
    (F) os ≤ 1/2^40 := by
  simp only [single,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Accept.consecutive_iff] at h
  rcases h with (he|⟨hg,hl⟩)|⟨hg,ha⟩
  · exact Fringe.joint bits t d rows os hd (by omega) ((Chronology.size n os).trans he)
  · exact (measureReal_mono (Margin.shrink bits t hd hu os)).trans
      (Taper.joint76 bits rows t os hl hg)
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans ?_
  obtain ⟨xs,ys,rfl,ht,hy⟩ := Accept.decompose os
  exact Ramp.joint76 bits rows t ys xs ht (hy.trans_le ha) ((Chronology.size _ _).trans hg)

theorem covered (hd : 42 ≤ d) (hu : d ≤ 76) (h : covers n os) :
    (F) os ≤ 1/2^40 := by
  rcases Bool.or_eq_true_iff.mp h with ha|hb
  · exact one t d bits rows os hd hu ha
  exact (measureReal_mono (Profile.compact bits t hd os)).trans
    (one t d bits rows _ hd hu hb)

theorem cone_split (v : Batch (n+1)) (h : Tilt.failure bits t d (o::os) v) :
    Tilt.failure bits t d os v ∨ Tilt.failure bits t d (Cone.schedule n os o) v := by
  obtain ⟨i,hi,hn⟩ := h
  cases i with
  | zero =>
    right
    refine ⟨0,Nat.succ_pos _,?_⟩
    obtain ⟨hl,hr⟩ := Cone.logic_pair bits os o
    obtain ⟨hw,hz⟩ := Cone.wires_pair bits v.1 v.2.1 v.2.2 t os o
    simpa only [Cone.schedule,Cone.gate_value,Cone.gate_logic,hl,hr,hw,hz] using hn
  | succ j => exact Or.inl ⟨j,Nat.lt_of_succ_lt_succ hi,hn⟩

theorem charge (hd : 42 ≤ d) (hu : d ≤ 76) (hp : paid n os o) :
    (F) (o::os) ≤ (F) os + 1/2^40 := by
  rcases Bool.or_eq_true_iff.mp hp with h|h
  · exact (covered t d bits rows _ hd hu h).trans (le_add_of_nonneg_left measureReal_nonneg)
  exact (measureReal_mono (show Set.ofPred (Tilt.failure bits t d (o::os)) ⊆
    Set.ofPred (Tilt.failure bits t d os) ∪
      Set.ofPred (Tilt.failure bits t d (Cone.schedule n os o)) from
        cone_split t d bits os o)).trans
          ((measureReal_union_le _ _).trans (add_le_add le_rfl (covered t d bits rows _ hd hu h)))
end Circuit.Screen
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
