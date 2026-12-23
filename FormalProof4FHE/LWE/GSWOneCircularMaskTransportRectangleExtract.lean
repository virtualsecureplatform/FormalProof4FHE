import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleEnergy

/-! # Extracting the signed sum at a prescribed set of split pairs -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Interaction GSWSampling Prediction Parity Extrapolate Tangent Tangent.Clique Sides

variable {q l n m d : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n)
  (χ : ProbComp (ZMod q)) (fit : d * (m*m) ≤ n)
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p) (r : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) l (errorCount g n p)
local notation "Freq" => Bits n × Bits n

def folded (w : Freq) := combine (halves e w).1 (halves e w).2
def support (x : Bits l) := Finset.univ.filter fun i ↦ x i = true

theorem support_eq (w : Freq) : support (folded e w) = splitPairs e w := by
  ext i
  rw [splitPairs,Shared.disagreement,Finset.mem_filter]
  rw [support,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,folded,combine]
  cases (halves e w).1 i <;> cases (halves e w).2 i <;> decide

theorem orthogonal (x z : Bits l) :
    (𝔼 y, (walsh x y : ℝ) * walsh z y) = if x = z then 1 else 0 := by
  have h (u v : Bits l) : walsh u v = walsh v u := by simp [walsh,Bool.and_comm]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [h x, h z, SearchFiber.orthogonal]
  split <;> simp

theorem entry_eq (a y : Bits l) (w : Freq) :
    entry e χ g p D a y w =
      (walsh (folded e w) y : ℝ) * walsh (folded e w) a * entry e χ g p D a a w := by
  have hu : (walsh (folded e w) a : ℝ)^2 = 1 := by
    rcases Parity.unit (folded e w) a with h | h <;> norm_num [h]
  rw [entry,entry,Finset.mul_expect]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  have he (u : Bits l) (f : Bits n → Bits n → ℝ) :
      atSecret (joinKey e (u,b)) f w =
        transform f w * ((walsh (first e (combine w.1 w.2)) b : ℝ) * walsh (folded e w) u) := by
    rw [atSecret,mul_assoc,Shared.product,Paired.character]
    rfl
  rw [he,he]
  generalize transform _ w = x
  generalize (walsh (first e (combine w.1 w.2)) b : ℝ) = z
  linear_combination -(x*z*(walsh (folded e w) y : ℝ)) * hu

def grid (y : Bits l) := runGrid r (Shared.full r (branch e fit g p D y))

noncomputable def value (a y : Bits l) :=
  2 * (factor r : ℝ)^2 * delta (Twin.fixed χ M a) ($ᵗ Raw) (grid e fit g p D r y)

noncomputable def coeffAt (a : Bits l) (w : Freq) := entry e χ g p D a a w *
    Sides.multiplier 1 r (touched fit false w.2) * Sides.multiplier 1 r (touched fit true w.1)

theorem expansion (hr : r^2 ≤ m) (a y : Bits l) :
    value e χ fit g p D r a y =
      ∑ w : Freq, (walsh (folded e w) y : ℝ) * walsh (folded e w) a *
        coeffAt e χ fit g p D r a w := by
  rw [value,grid,Shared.full_delta _ _ _ _ hr _ (conditional e χ fit g p D a y)]
  rw [general_residual 1 r _ (entry e χ g p D a y)
    (fun w ↦ touched fit true w.1) (fun w ↦ touched fit false w.2) (fun _ _ ↦ rfl)]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [entry_eq,coeffAt]; ring

noncomputable def bucket (x : Bits l) :=
  ∑ w ∈ Finset.univ.filter (fun w : Freq ↦ folded e w = x), Shared.term fit g p χ D r w

theorem extract (hr : r^2 ≤ m) (x : Bits l) :
    (𝔼 a, (walsh x a : ℝ) * 𝔼 y, (walsh x y : ℝ) * value e χ fit g p D r a y) =
      bucket e χ fit g p D r x := by
  simp only [expansion e χ fit g p D r hr, Finset.mul_sum, Finset.expect_sum_comm]
  rw [bucket,Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [← mul_assoc,← Finset.expect_mul,orthogonal]
  split
  next h =>
    have hu (i : Bits l) : (walsh (folded e w) i : ℝ) * walsh (folded e w) i = 1 := by
      rcases Parity.unit (folded e w) i with h | h <;> norm_num [h]
    simp only [h,ite_true,mul_one,hu,one_mul,coeffAt, ← Finset.expect_mul,diagonal,Shared.term]
  next h =>
    simp [Ne.symm h]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
