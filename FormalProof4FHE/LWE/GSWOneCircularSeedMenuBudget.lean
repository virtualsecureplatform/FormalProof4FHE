import FormalProof4FHE.LWE.GSWOneCircularSeedEnvelopeNative

/-! # The number of selectable low residues -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SeedMenu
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

open FreeSet (aux rounds)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "t" => (width (FreeSet.index k)/3)
local notation "R₀" => rounds k

def reserve := t * (d+1) + 2*w
def bits := n - reserve k

theorem small (hr : 3 ≤ R₀) : R₀ * reserve k ≤ n := by
  have hw : 1 ≤ w := by
    change 1 ≤ (FreeSet.index k + 1)^2
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hd : 6 ≤ d := by
    unfold aux
    exact (show 6 ≤ 2*R₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hx : reserve k ≤ w * (d-1) := by
    have ha := Nat.mul_le_mul_right (d+1) (show 3*t ≤ w by omega)
    have hc : w*(d-1) + w = w*d := by
      rw [Nat.mul_sub]
      simpa only [mul_one] using Nat.sub_add_cancel (Nat.le_mul_of_pos_right w (by omega : 0 < d))
    have he := Nat.mul_le_mul_left w hd
    unfold reserve
    nlinarith only [ha,hc,he]
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
  calc
    _ ≤ R₀ * (w*(d-1)) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 2*R₀*w*(d-1) := by ring
    _ = _ := rfl

theorem fits (hr : 3 ≤ R₀) : reserve k ≤ n :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < R₀)).trans (small k hr)

theorem space (hr : 3 ≤ R₀) {l₀ : ℕ} (hl : l₀ ≤ 2^bits k) :
    l₀ * Fintype.card (Recycle.Col v d) * 2^(2*w) ≤ 2^n := by
  have hc : Fintype.card (Recycle.Col v d) = 2^(t*(d+1)) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_mul,pow_succ]
  rw [hc]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)).trans ?_
  rw [← pow_add,← pow_add,add_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_add_cancel (fits k hr)).le

theorem mask_space (hr : 3 ≤ R₀) {l₀ : ℕ} (hl : l₀ ≤ 2^bits k) :
    l₀ * Fintype.card (Recycle.Vec v d) * 2^(2*w) ≤ 2^n := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)).trans (space k hr hl)
  rw [Fintype.card_prod]
  exact Nat.le_mul_of_pos_right _ Fintype.card_pos

end

theorem fraction (p : ℕ) : ∀ᶠ i in atTop,
    p * Nat.choose (aux i) 2 ≤ (p+1) * bits i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (p+3))] with i hi
  have he := (Nat.mul_le_mul_right (reserve i) (show p+1 ≤ rounds i by omega)).trans
    (small i (by omega))
  have hh : bits i + reserve i = Nat.choose (aux i) 2 := Nat.sub_add_cancel (fits i (by omega))
  have hd := congrArg (fun z ↦ (p+1)*z) hh
  nlinarith only [he,hd]

end FormalProof4FHE.LWE.GSWOneCircular.SeedMenu
