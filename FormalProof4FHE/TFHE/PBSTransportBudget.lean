module
public import FormalProof4FHE.TFHE.PBSTransportGate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op) (o : Op)
local notation "A" => logic (Shared.Circuit.source bits) os (Prod.fst o)
local notation "B" => logic (Shared.Circuit.source bits) os (Prod.snd o)

variable (rows : RowLaws stock) (P : Batch (n+1) → Prop)

def excess (k : ℝ) :=
  extra (stockLaw rows (n+1)) P (view bits t os o) observe k

def pairs := collision (stockLaw rows (n+1)) P (view bits t os o) observe

theorem local_bound (d : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o d w} ≤
      k * Dense.bill d + excess bits t os o rows P k := by
  refine (measureReal_mono ?_).trans (adjusted t A B rows P (view bits t os o) d k hk)
  exact fun w h => ⟨h.1,actual bits t os o d w h.2⟩

theorem tolerance {d a b : ℕ} (hb : Dense.bill d ≤ 1/2^b)
    (h : pairs bits t os o rows P * 2^(2*a) ≤ 2^b) :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o d w} ≤ 1/2^a := by
  refine (measureReal_mono ?_).trans (powered t A B rows P (view bits t os o) hb h)
  exact fun w e => ⟨e.1,actual bits t os o d w e.2⟩

theorem local42 :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o 42 w} ≤
      1/2^42 + excess bits t os o rows P (2^81) :=
  (local_bound bits t os o rows P 42 _ (by norm_num)).trans
    (add_le_add_left ((mul_le_mul_of_nonneg_left Dense.bill42 (by norm_num :
      (0:ℝ) ≤ 2^81)).trans (by norm_num)) _)

theorem local48 :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o 48 w} ≤
      1/2^42 + excess bits t os o rows P (2^53) :=
  (local_bound bits t os o rows P 48 _ (by norm_num)).trans
    (add_le_add_left ((mul_le_mul_of_nonneg_left Dense.bill48 (by norm_num :
      (0:ℝ) ≤ 2^53)).trans (by norm_num)) _)

theorem pairs42 (h : pairs bits t os o rows P ≤ 2^39) :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o 42 w} ≤ 1/2^42 :=
  tolerance bits t os o rows P Dense.bill42
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num))

theorem pairs48 (h : pairs bits t os o rows P ≤ 2^11) :
    (stockLaw rows (n+1)).real {w | P w ∧ missed bits t os o 48 w} ≤ 1/2^42 :=
  tolerance bits t os o rows P Dense.bill48
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num))

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
