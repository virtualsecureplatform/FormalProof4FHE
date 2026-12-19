module
public import FormalProof4FHE.TFHE.PBSProfileBridge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
local notation "μ" => stockLaw rows (n+1)

def blind (j : Step) (p : Vector × Batch (n+1)) := rotation bits j p.2 p.1

def blindLaw (n : ℕ) := (uniform Vector).prod (stockLaw rows (n+1))

instance blindProb (n : ℕ) : IsProbabilityMeasure (blindLaw rows n) := by
  unfold blindLaw; infer_instance

theorem blind_ref (d : ℕ) (j : Step) :
    (blindLaw rows n).real {p | alarm t d (blind bits j p)} ≤ Dense.bill d := by
  simp only [blind]
  rw [blindLaw,Coupled.mean_left μ (fun u v => alarm t d (rotation bits j v u))]
  refine Finset.expect_le Finset.univ_nonempty fun u _ => ?_
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (Transport.reference t (logic (Shared.Circuit.source bits) j.1 j.2.1)
      (logic (Shared.Circuit.source bits) j.1 j.2.2) d rows (n+1) u)
  exact fun w h => (alarm_iff bits t d j w u).mp h

theorem blind_support (j : Step) (y : Trace)
    (h : allHits (blindLaw rows n) (blind bits) j y = 0) :
    hits μ (first bits t) (readout bits t) j y = 0 := by
  simp only [allHits,blind] at h
  rw [blindLaw,Coupled.mean_left μ (fun u v => rotation bits j v u = y)] at h
  exact Transport.support μ (first bits t j) (Transport.view bits t j.1 j.2)
    (rotation bits j) y h

def addressLaw (n : ℕ) := (stockLaw rows (n+1)).prod (Address.testLaw rows)

instance addressProb (n : ℕ) : IsProbabilityMeasure (addressLaw rows n) := by
  unfold addressLaw; infer_instance

def target (j : Step) := Address.score bits t j.1 j.2

theorem address_ref (d : ℕ) (j : Step) :
    (addressLaw rows n).real {p | Address.alert d (target bits t j p)} ≤ Address.bill d :=
  Address.reference bits t j.1 j.2 rows d

theorem address_support (j : Step) (y : Address.Signal)
    (h : allHits (addressLaw rows n) (target bits t) j y = 0) :
    hits μ (first bits t) (address bits t) j y = 0 :=
  Address.supported μ (Address.testLaw rows) (first bits t j) (Address.sample bits t j.1 j.2)
    (Address.observe bits t j.1 j.2) (Address.sample_atom bits t j.1 j.2 rows) y h
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
