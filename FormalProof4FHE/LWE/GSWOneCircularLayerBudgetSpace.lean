import FormalProof4FHE.LWE.GSWOneCircularLayerQueriesStored

/-! # Trading Boolean depth for adaptive query count and degree -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LayerBudget
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open LayerQueries (Fits)
open MaskLayers (digits)
open CubeBlock (labels)
open PrecisionBudget (span)
open FreeSet (rounds)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

section

variable {d m a t r c v b j n u : ℕ}
variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => span k
local notation "R" => rounds k
local notation "B" => digits k
local notation "w" => width (FreeSet.index k)
local notation "h" => (labels k + width (FreeSet.index k))

def Plan (k d v b : ℕ) :=
  ∃ a r j : ℕ, r ≤ width (FreeSet.index k) ∧ width (FreeSet.index k) ≤ r*a ∧
    b ≤ 2^j ∧ (d+a+4)*digits k + 2*(v*r+1) + j ≤ 5*span k

theorem base : 128 * (L * R) ≤ 2^B := by
  have ha := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hb := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le
  refine (Nat.mul_le_mul_left (2^7) (Nat.mul_le_mul ha hb)).trans_eq ?_
  rw [← pow_add,← pow_add]
  unfold digits rounds
  congr 1
  omega

theorem blocks (hr : 1 ≤ R) : h ≤ 2^(2*B) := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have he : 1 ≤ L^2 * R^2 := Nat.mul_pos (by positivity) (by positivity)
  have hx := PairQueries.space k hr (r := 0) (by rw [mul_assoc]; omega)
  unfold PairQueries.margin SeedBudget.extra at hx
  calc
    _ ≤ 128*L^2*R^2 := by omega
    _ ≤ (128 * (L * R))^2 := by rw [mul_pow,mul_pow]; nlinarith
    _ ≤ (2^B)^2 := Nat.pow_le_pow_left (base k) 2
    _ = _ := by rw [← pow_mul,mul_comm B]

def inner (k q j : ℕ) := 2^(2*(q+1)+j+digits k)

theorem queries (hr : 1 ≤ R) (hq : r ≤ 5*L) (hb : b ≤ 2^j) :
    NativeCube.Room (inner k r j) (r+1) (r+1+1) b w := by
  have hl : 1 ≤ L := hr.trans (Nat.log_le_self _ _)
  have he : r+1+1+w+1+1 ≤ 2^B := by
    have := Nat.le_mul_of_pos_right L hr
    have := FreeSet.above k hr
    have := base k
    omega
  unfold inner NativeCube.Room
  conv_rhs => rw [pow_add,pow_add,show 2*(r+1) = (r+1)+(r+1) by omega,pow_add]
  rw [mul_assoc (2^(r+1)*2^(r+1))]
  refine Nat.mul_le_mul_left _ ?_
  calc
    _ ≤ 2^j * (r+1+1+w+1+1) := by
      rw [mul_add,mul_one]
      have hh := Nat.le_mul_of_pos_left (r+1+1+w+1) (by positivity : 0 < 2^j)
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ he

def outer (k d a q j : ℕ) :=
  inner k q j * ((2*(8*width (FreeSet.index k))+1)^(d+a) * width (FreeSet.index k))

theorem total (hr : 1 ≤ R) (hs : (d+a+4)*B + 2*(r+1) + j ≤ 5*L) :
    outer k d a r j * h ≤ N := by
  obtain ⟨_,he⟩ := MaskLayers.range k hr
  have hw : w ≤ 2^B := by omega
  calc
    _ ≤ inner k r j * ((2^B)^(d+a) * 2^B) * 2^(2*B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left he _) hw))
        (blocks k hr)
    _ = 2^((d+a+4)*B + 2*(r+1) + j) := by
      unfold inner
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      congr 1
      ring
    _ ≤ 2^(5*L) := Nat.pow_le_pow_right (by decide) hs
    _ ≤ N := by
      rw [mul_comm 5,pow_mul,size_eq]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) 5).trans
        (Nat.le_mul_of_pos_left _ (by decide))

theorem fits (hr : 1 ≤ R) (hv : r ≤ w) (hb : b ≤ 2^j)
    (hs : (d+a+4)*B + 2*(v*r+1) + j ≤ 5*L) :
    Fits k d v b (outer k d a (v*r) j) (inner k (v*r) j) h w r a := by
  have hw := (MaskLayers.range k hr).1
  have he := total k hr hs
  have hp : 0 < w := by omega
  have hn : 0 < outer k d a (v*r) j := by unfold outer inner; positivity
  have hh : h ≤ N := (Nat.le_mul_of_pos_left _ hn).trans he
  refine ⟨⟨Nat.le_mul_of_pos_right _ (by positivity),
    (Nat.le_mul_of_pos_right _ (by positivity)).trans he,
    ⟨he,?_⟩,queries k hr (by omega) hb⟩,hw,hv,le_rfl⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.succ_le_succ hh) _).trans
    (CubeBlock.fit k))

end

end FormalProof4FHE.LWE.GSWOneCircular.LayerBudget
