import FormalProof4FHE.LWE.GSWOneCircularPairCertificatesView

/-! # Marginal prices and asymptotic decay for a random block -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PairCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

section

variable {n : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Pair" => Fin n × Fin n
variable (H : Finset (Fin n)) (J : Type) [Fintype J] [Nonempty J]

def event (p : Pair) := BlockChance.touched H {p} J

noncomputable def marginal (n m : ℕ) : ℝ :=
  (m * (↑(m-1 : ℕ) : ℝ)) / (n * (↑(n-1 : ℕ) : ℝ))

theorem positive (hn : 2 ≤ n) : 0 < n * (↑(n-1 : ℕ) : ℝ) := by
  have : 0 < n-1 := by omega
  positivity

theorem price_le (hn : 2 ≤ n) (p : Pair) :
    RareShift.chance (event H J p) ≤ marginal n H.card := by
  rw [marginal,le_div_iff₀ (positive hn),mul_comm]
  simpa only [event,Finset.card_singleton,Nat.cast_one,one_mul] using BlockChance.weighted H {p} J

theorem paid {r m l : ℕ} (hn : 2 ≤ n) (hr : Room n m r l) :
    (2*l:ℝ) * (r * marginal n m) ≤ 1 := by
  rw [marginal,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (positive hn),one_mul,← mul_assoc]
  unfold Room at hr
  exact_mod_cast hr

end

noncomputable def tail (i : ℕ) := (1/(rounds i:ℝ))^rounds i

theorem ratio {n r m : ℕ} (k : ℕ) (hn : 2 ≤ n) (hr : Room n m r (band k)) :
    2 * (rounds k:ℝ) * (r * marginal n m) ≤ 1/(rounds k:ℝ) := by
  have h : 0 < (rounds k:ℝ) := by unfold rounds; positivity
  rw [le_div_iff₀ h]
  refine le_trans (b := 2 * (band k:ℝ) * (r * marginal n m)) ?_ (paid hn hr)
  rw [show band k = (rounds k)^2 from rfl,Nat.cast_pow]
  exact le_of_eq (by ring)

section

variable {n : ℕ}
local notation "Perm" => Equiv.Perm (Fin n)
variable (H : Finset (Fin n)) (J : Type) [Fintype J] [Nonempty J]

variable {X V : Type} [AddCommGroup X] (E : X → X → Prop) (detail : X → (Fin n × Fin n) → V)
  (d : Equiv.Perm (Fin n) × J → X)

theorem contract (hd : Admits E detail (event H J) d) {r : ℕ} (k : ℕ) (hn : 2 ≤ n)
    (hr : Room n H.card r (band k)) {f : X → ℝ} (hf : Fractional E detail r f)
    (hb : ∀ y, |f y| ≤ 1) : Bound d (rounds k) (tail k) f := by
  have h : 0 ≤ marginal n H.card := by unfold marginal; positivity
  have hu := local_of_fractional E detail _ d hd h (price_le H J hn) hf
  intro x
  refine (LocalChanges.bound d hu (by positivity) hb (rounds k) x).trans ?_
  rw [mul_one]
  exact pow_le_pow_left₀ (by positivity) (ratio k hn hr) _

end

open scoped Topology

theorem grows : Tendsto rounds atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [IntervalBits.log_grows.eventually (eventually_ge_atTop b)] with i hi
  exact hi.trans (Nat.le_succ _)

theorem tail_small : negligible (fun i ↦ ENNReal.ofReal (tail i)) := by
  rw [negligible_ofReal_iff (fun _ ↦ by unfold tail; positivity)]
  intro b
  have ht : Tendsto (fun i : ℕ ↦ (i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun i ↦ by unfold tail; positivity) ?_ ht
  filter_upwards [grows.eventually (eventually_ge_atTop (2^(b+1))),
    eventually_ge_atTop 1] with i hi hp
  have hw : 0 < (rounds i:ℝ) := by unfold rounds; positivity
  have hx : 1/(rounds i:ℝ) ≤ 1 / (2:ℝ)^(b+1) := by
    gcongr
    exact_mod_cast hi
  have hz : i^(b+1) ≤ (2^(b+1))^rounds i := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le _
  change (i:ℝ)^b * tail i ≤ (i:ℝ)⁻¹
  unfold tail
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (by positivity)).trans ?_
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,← one_div,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,← pow_succ]
  exact_mod_cast hz

end FormalProof4FHE.LWE.GSWOneCircular.PairCertificates
