import FormalProof4FHE.LWE.GSWOneCircularSmudgedRowDensity

/-! # From a valid refresh call to average error for a uniform bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SmudgedRow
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

open UniversalShuffle (price)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (error)

open RefreshStep (Near value rounded liftBit prepare step)

/-! ## One valid randomized refresh call suffices -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "step₀" => 2^(width (FreeSet.index k)-3)
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))

/-- Only valid bit inputs can be charged an error. -/
def Sound (s : Ks) (G : Row → Row) (Y : Row) :=
  ∀ x : Bool, Near s Y (liftBit p x) (tolerance k) → Near s (G Y) (liftBit p x) E₀

noncomputable def penalty (s : Ks) (G : Row → Row) (Y : Row) : ℝ :=
  if Sound k s G Y then 0 else 1

noncomputable def rate (s : Ks) (G : Row → Row) : ℝ := 𝔼 Y, penalty k s G Y

theorem nonneg (s : Ks) (G : Row → Row) (Y : Row) : 0 ≤ penalty k s G Y := by
  unfold penalty
  split <;> norm_num

theorem price (hr : Ready k) (s : Ks) (G : Row → Row) (Y : Row) :
    (𝔼 z : A₀, 𝔼 u : Ω, penalty k s G (Y + exactRow k s z + bump k u)) ≤
      8 * rate k s G :=
  smooth k hr.width_ok s Y _ (nonneg k s G)

def moved (V : Row) (z : Ω) (Y : Row) := Y + V + bump k z

theorem correct (hr : Ready k) {s : Ks} {Y V : Row} {x : ℕ} (hx : x ≤ 2*step₀)
    (hy : Near s Y (2*(x:R)) (4*E₀)) (hv : Near s V 0 B)
    (G : Row → Row) (z : Ω)
    (hg : Sound k s G (moved k V z (prepare step₀ Y))) :
    Near s (step step₀ (G ∘ moved k V z) Y) (x:R) (4*E₀) := by
  have hq : p = 2^w := by unfold modulus; rfl
  have hw := hr.width_ok
  have he := hr.inner
  have hp := (NativeHalf.even_of_width hq (by omega)).1
  obtain ⟨u,hz,hu⟩ := RefreshStep.rounding hp s Y hx (by omega) hy
  have h₁ := hg u (valid k hr hz hv z)
  let C := G (moved k V z (prepare step₀ Y))
  change (LatticeCrypto.centeredRepr (value s C - liftBit p u)).natAbs ≤ E₀ at h₁
  change Near s (rounded Y - C) (x:R) (4*E₀)
  rw [Near,RefreshStep.sub,show value s (rounded Y) - value s C - (x:R) =
    (value s (rounded Y) - (x:R) - liftBit p u) - (value s C - liftBit p u) by abel]
  exact (centeredRepr_sub_natAbs_le _ _).trans (by omega)

end

/-! ## Average error on a covering set of fresh inputs -/

section
variable {A C : Type} [Fintype A] [Fintype C] [Nonempty C]

theorem covered (hc : Fintype.card C ≤ Fintype.card A)
    (f : A → ℝ) (g : C → ℝ) (hg : ∀ z, 0 ≤ g z) (e : C → A)
    (h : ∀ y, 0 < f y → ∃ z, e z = y ∧ f y ≤ g z) :
    (𝔼 y, f y) ≤ 𝔼 z, g z := by
  classical
  have hp (y : A) (z : C) : 0 ≤ if e z = y then g z else 0 := by
    split <;> simp [hg]
  have hx : ∑ y, f y ≤ ∑ z, g z := by
    calc
      _ ≤ ∑ y, ∑ z, if e z = y then g z else 0 := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rcases le_or_gt (f y) 0 with hn|hn
        · exact hn.trans (Finset.sum_nonneg fun z _ ↦ hp y z)
        obtain ⟨z,hz,he⟩ := h y hn
        refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ hp y v) (Finset.mem_univ z))
        rwa [ite_eq_left hz]
      _ = _ := by rw [Finset.sum_comm]; simp
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  refine (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun z _ ↦ hg z)
    (by exact_mod_cast Fintype.card_pos (α := C)) (by exact_mod_cast hc)

end

/-! ## Comparison with one independent bit and a broad uniform error -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

abbrev Draw := (A₀) × Bool × Fin (2*tolerance k+1)

def encrypt (s : Ks) (r : Draw k) : Row :=
  (r.1,binaryEmbed s ⬝ᵥ r.1 + liftBit p r.2.1 + ((r.2.2.val:R) - ↑(tolerance k)))

noncomputable def loss (s : Ks) (G : Row → Row) (r : Draw k) : ℝ :=
  if Near s (G (encrypt k s r)) (liftBit p r.2.1) E₀ then 0 else 1

/-- Fresh ciphertext of an independent uniform bit with a uniform
signed error of magnitude at most seven thirty-seconds of the modulus. -/
noncomputable def errorRate (s : Ks) (G : Row → Row) : ℝ := 𝔼 r, loss k s G r

theorem cardinal (hr : Ready k) : Fintype.card (Draw k) ≤ Fintype.card (Row) := by
  simp only [Draw,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have h₁ := (allowance k hr).2
  have h₂ := base k hr.width_ok
  omega

theorem represent (s : Ks) (Y : Row) (x : Bool)
    (hy : Near s Y (liftBit p x) (tolerance k)) :
    ∃ r : Draw k, encrypt k s r = Y ∧ r.2.1 = x := by
  let z := value s Y - liftBit p x
  let i := LatticeCrypto.centeredRepr z
  change i.natAbs ≤ tolerance k at hy
  let j : Fin (2*tolerance k+1) := ⟨(i+tolerance k).toNat,by omega⟩
  have hj : (j.val:ℤ) - tolerance k = i := by unfold j; simp only; omega
  have h : (j.val:R) - ↑(tolerance k) = z := by
    have hc := congrArg (fun l : ℤ ↦ (l:R)) hj
    simpa only [Int.cast_sub,Int.cast_natCast,i,← LatticeCrypto.centeredRepr_intCast] using hc
  refine ⟨(Y.1,x,j),?_,rfl⟩
  apply Prod.ext
  · rfl
  simp only [encrypt,h,z,value]
  abel

theorem average (hr : Ready k) (s : Ks) (G : Row → Row) :
    rate k s G ≤ errorRate k s G := by
  refine covered (cardinal k hr) (penalty k s G) (loss k s G) ?_ (encrypt k s) ?_
  · intro r
    unfold loss
    split <;> norm_num
  intro Y hh
  by_cases hy : Sound k s G Y
  · simp [penalty,hy] at hh
  have hn := hy
  unfold Sound at hn
  push Not at hn
  obtain ⟨x,hx,hg⟩ := hn
  obtain ⟨r,hr₀,hr₁⟩ := represent k s Y x hx
  exact ⟨r,hr₀,by simp [loss,hr₀,hr₁,hg,penalty,hy]⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SmudgedRow
