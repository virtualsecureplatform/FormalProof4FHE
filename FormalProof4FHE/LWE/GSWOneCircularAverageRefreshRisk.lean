import FormalProof4FHE.LWE.GSWOneCircularRefreshTraceSampler

/-! # Average error across the randomized refresh calls -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AverageRefresh
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)
open FreeSet (aux)

open FirstMask (draw)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (error)

open PublicRefresh (put withRow recoder)

open SmudgedRow (exactRow penalty errorRate)

open RefreshTrace (Slots vary reroll charge output)

/-! ## Invariance of the ordinary sampler and public coins -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

def patch (l : Col) (a : A₀) : As :=
  Matrix.of fun i j ↦ if j = l then a i else 0

theorem draw_eq (s : Ks) (l : Col) (a : A₀) (A : As) (f : Ys) :
    vary k s l a (draw s f A) = draw s f (A + patch k l a) := by
  apply Prod.ext
  · ext i j
    by_cases hj : j = l <;> simp [vary,put,PublicRefresh.row,FirstMask.draw,patch,exactRow,hj]
  funext j
  by_cases hj : j = l
  · subst j
    simp only [vary,put,PublicRefresh.row,FirstMask.draw,patch,exactRow,↓reduceIte,Prod.snd_add,Pi.add_apply,
      vecMul,Matrix.add_apply,of_apply]
    rw [show (fun i ↦ A i l + a i) = (fun i ↦ A i l) + a by rfl,dotProduct_add]
    abel
  simp [vary,put,FirstMask.draw,patch,vecMul,hj]

theorem law (s : Ks) (l : Col) (a : A₀) (H : Tr → ℝ) :
    (expectation (trial s) fun X ↦ H (vary k s l a X)) = expectation (trial s) H := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight (patch k l a)) _ _ fun A ↦ ?_
  exact congrArg (expectation errors) (funext fun f ↦ congrArg H (draw_eq k s l a A f))

theorem roll (i : Fin t) (u : Ω) (H : Tape → ℝ) :
    (𝔼 T, H (reroll k i u T)) = 𝔼 T, H T :=
  Fintype.expect_equiv (Equiv.addRight (Pi.single i u)) _ _ fun _ ↦ rfl

end

/-! ## Finite expectations and support bounds -/

section
variable {V U : Type} [Fintype V] [Fintype U]

theorem exchange (P : ProbComp V) (H : V → U → ℝ) :
    (expectation P fun X ↦ 𝔼 u, H X u) = 𝔼 u, expectation P (fun X ↦ H X u) := by
  simp only [expectation,Finset.mul_expect]
  rw [Finset.expect_sum_comm]

theorem distribute (P : ProbComp V) (H : V → U → ℝ) :
    (expectation P fun X ↦ ∑ u, H X u) = ∑ u, expectation P (fun X ↦ H X u) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem integrate (P : ProbComp V) {f g : V → ℝ} (h : ∀ X ∈ support P, f X ≤ g X) :
    expectation P f ≤ expectation P g := by
  refine Finset.sum_le_sum fun X _ ↦ ?_
  by_cases hx : X ∈ support P
  · exact mul_le_mul_of_nonneg_left (h X hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

end

/-! ## Mean penalty of each call under the actual ordinary distribution -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "t" => (width (FreeSet.index k)/3)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

theorem resample (s : Ks) (l : Col) (i : Fin t) (H : Tr → Tape → ℝ) :
    (expectation (trial s) fun X ↦ 𝔼 T : Tape, 𝔼 a : A₀, 𝔼 u : Ω,
      H (vary k s l a X) (reroll k i u T)) = 𝔼 T, expectation (trial s) (fun X ↦ H X T) := by
  have he (T : Tape) (a : A₀) (u : Ω) :
      (expectation (trial s) fun X ↦ H (vary k s l a X) (reroll k i u T)) =
        expectation (trial s) (fun X ↦ H X (reroll k i u T)) :=
    law k s l a (fun X ↦ H X (reroll k i u T))
  simp only [exchange,he,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm]
  have hh (u : Ω) :
      (𝔼 T : Tape, expectation (trial s) (fun X ↦ H X (reroll k i u T))) =
        𝔼 T, expectation (trial s) (fun X ↦ H X T) :=
    roll k i u (fun T ↦ expectation (trial s) fun X ↦ H X T)
  simp only [hh,Finset.expect_const Finset.univ_nonempty]

noncomputable def conditional (s : Ks) (c : Col) (F : Map) :=
  expectation (trial s) fun X ↦ errorRate k s (withRow k c X F)

noncomputable def risk (c : Col) (F : Map) := 𝔼 s : Ks, conditional k s c F

theorem per_call (hr : SmudgedRow.Ready k) {c : Col} {j : ℕ → Col} {F : Map}
    (hj : Slots k c j F) (s : Ks) (x : Bool) (i : Fin t) :
    (𝔼 T, expectation (trial s) fun X ↦ charge k s c j F x X T i) ≤
      8 * conditional k s c F := by
  have he := resample k s (j i.val) i (fun X T ↦ charge k s c j F x X T i)
  rw [← he,conditional,← expectation_const_mul]
  refine UniversalShuffle.integrate _ fun X ↦ ?_
  conv_rhs => rw [← Finset.expect_const (ι := Tape) Finset.univ_nonempty
    (8 * errorRate k s (withRow k c X F))]
  exact Finset.expect_le_expect fun T _ ↦ RefreshTrace.randomized k hr hj s x X T i

end

/-! ## The public recoder pays at most eight times the fresh-bit error per round -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

theorem fixed (hr : SmudgedRow.Ready k) {c : Col} {j : ℕ → Col} {F : Map}
    (hj : Slots k c j F) (s : Ks) (x : Bool) :
    (𝔼 T, BitScale.loss k {c} (output k c j F T) s x) ≤
      (↑(t:ℕ) : ℝ) * (8 * conditional k s c F) := by
  have h₁ (T : Tape) : BitScale.loss k {c} (output k c j F T) s x ≤
      ∑ i : Fin t, expectation (trial s) fun X ↦ charge k s c j F x X T i := by
    rw [← distribute]
    exact integrate _ fun _ hx ↦ RefreshTrace.bound k hr hj s x T hx
  refine (Finset.expect_le_expect fun T _ ↦ h₁ T).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ per_call k hr hj s x i).trans ?_
  simp [Finset.sum_const,nsmul_eq_mul]

theorem average (hr : SmudgedRow.Ready k) {c : Col} {j : ℕ → Col} {F : Map}
    (hj : Slots k c j F) :
    (𝔼 T, BitScale.risk k {c} (output k c j F T)) ≤
      (↑(t:ℕ) : ℝ) * (8 * risk k c F) := by
  unfold BitScale.risk risk
  rw [Finset.expect_comm,Finset.mul_expect,Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (ι := Bool) Finset.univ_nonempty
    ((↑(t:ℕ) : ℝ) * (8 * conditional k s c F))]
  exact Finset.expect_le_expect fun x _ ↦ fixed k hr hj s x

end

end FormalProof4FHE.LWE.GSWOneCircular.AverageRefresh
