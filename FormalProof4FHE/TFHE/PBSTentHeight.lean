module
public import FormalProof4FHE.TFHE.PBSCountdownStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (height total)

/-- Neighboring values in the digit count agree or differ by exactly a factor two. -/
def closePair (a b : ℕ) := a = b ∨ 2*a = b ∨ a = 2*b

theorem places (n : ℕ) (z : ℤ) :
    height (n+1) (4*z) = 4*height n z ∧
    height (n+1) (4*z+1) = 2*height n z ∧
    height (n+1) (4*z+2) = max (height n z) (height n (z+1)) ∧
    height (n+1) (4*z+3) = 2*height n (z+1) := by
  simp only [height,show 4*z/4 = z by omega,show 4*z%4 = 0 by omega,
    show (4*z+1)/4 = z by omega,show (4*z+1)%4 = 1 by omega,
    show (4*z+2)/4 = z by omega,show (4*z+2)%4 = 2 by omega,
    show (4*z+3)/4 = z by omega,show (4*z+3)%4 = 3 by omega]
  norm_num

theorem pair (n : ℕ) (z : ℤ) :
    closePair (height n z) (height n (z+1)) := by
  induction n generalizing z with
  | zero => simp only [height,Slope.choices,ite_true,closePair];split_ifs <;> omega
  | succ n ih =>
    have hi := ih (z/4)
    obtain ⟨h₀,h₁,h₂,h₃⟩ := places n (z/4)
    have h₄ := (places n (z/4+1)).1
    unfold closePair at hi ⊢
    rcases show z = 4*(z/4) ∨ z = 4*(z/4)+1 ∨ z = 4*(z/4)+2 ∨ z = 4*(z/4)+3 by
      omega with hz|hz|hz|hz
    all_goals
      rw [show height (n+1) z = _ from congrArg (height (n+1)) hz,
        show height (n+1) (z+1) = _ from congrArg (fun t => height (n+1) (t+1)) hz]
    · omega
    · rw [show 4*(z/4)+1+1 = 4*(z/4)+2 by omega];omega
    · rw [show 4*(z/4)+2+1 = 4*(z/4)+3 by omega];omega
    rw [show 4*(z/4)+3+1 = 4*(z/4+1) by omega];omega

def equalPart (a b : ℕ) := if a = b then a else 0
def tie (n : ℕ) (z : ℤ) := equalPart (height n z) (height n (z+1))

theorem totals (n : ℕ) (z : ℤ) :
    let a := height n z
    let b := height n (z+1)
    3*(height (n+1) (4*z) + height (n+1) (4*z+1) + height (n+1) (4*z+2) +
      height (n+1) (4*z+3)) + tie n z = 20*a + 8*b ∧
    3*(tie (n+1) (4*z) + tie (n+1) (4*z+1) + tie (n+1) (4*z+2) +
      tie (n+1) (4*z+3)) + 4*tie n z = 2*a + 2*b := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := places n z
  have h₄ := (places n (z+1)).1
  simp only [tie,h₀,h₁,show 4*z+1+1 = 4*z+2 by omega,h₂,show 4*z+2+1 = 4*z+3 by omega,h₃,
    show 4*z+3+1 = 4*(z+1) by omega,h₄]
  have hh := pair n z
  unfold closePair at hh
  unfold equalPart
  split_ifs <;> omega
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
