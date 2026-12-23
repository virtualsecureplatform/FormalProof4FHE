module
public import FormalProof4FHE.TFHE.PBSEdgeBody
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Edge
open Triple.Dormant Double Fiber
def slope (j : ℤ) := sign j - sign (j-1)

theorem positive_slope (j : ℤ) : 0 < slope j ↔ j % 2048 = 0 := by
  unfold slope sign
  split_ifs <;> omega

theorem negative_slope (j : ℤ) : slope j < 0 ↔ j % 2048 = 1024 := by
  unfold slope sign
  split_ifs <;> omega

theorem derivative (r m j : ℤ) :
    delta r m j - delta r m (j-1) = slope (j-(m+r)) - slope (j-r) := by
  rw [delta,delta,show j-1-(m+r)=j-(m+r)-1 by ring,
    show j-1-r=j-r-1 by ring,slope,slope]
  ring

theorem signed {r m s n : ℤ}
    (h : ∀ i : Index, delta r m i.val = delta s n i.val) :
    (m-n) % 2048 = 0 ∨ (m+n) % 2048 = 0 := by
  have he (j : ℤ) : slope (j-(m+r)) - slope (j-r) =
      slope (j-(n+s)) - slope (j-s) := by
    rw [← derivative,← derivative,eq _ _ _ _ h,eq _ _ _ _ h]
  have hz (x : ℤ) (hx : x % 1024 ≠ 0) : slope x = 0 := by
    have hn : ¬0 < slope x := by rw [positive_slope];omega
    have hp : ¬slope x < 0 := by rw [negative_slope];omega
    omega
  by_cases hm : m % 1024 = 0
  · have hn : n % 1024 = 0 := by
      have he' := orientation (fun i => (h i).symm)
      omega
    have h₀ : m % 2048 = 0 ↔ n % 2048 = 0 := by
      constructor
      · intro hm'
        have ha := eq _ _ _ _ h s
        unfold delta sign at ha
        split_ifs at ha <;> omega
      intro hn'
      have ha := eq _ _ _ _ h r
      unfold delta sign at ha
      split_ifs at ha <;> omega
    omega
  have hl := he r
  have hr := he (m+r)
  rw [hz _ (by omega : (r-(m+r))%1024 ≠ 0),sub_self,show slope 0 = 2 by decide] at hl
  rw [sub_self,hz _ (by omega : (m+r-r)%1024 ≠ 0),show slope 0 = 2 by decide] at hr
  have hu : slope (r-(n+s)) < 0 ∨ 0 < slope (r-s) := by omega
  have hv : 0 < slope (m+r-(n+s)) ∨ slope (m+r-s) < 0 := by omega
  rw [negative_slope,positive_slope] at hu
  rw [positive_slope,negative_slope] at hv
  omega
end Circuit.Edge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
