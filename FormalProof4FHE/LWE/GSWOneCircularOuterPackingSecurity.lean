import FormalProof4FHE.LWE.GSWOneCircularOuterPackingProduct

/-! # A square matrix of wide responses at the native LWE modulus -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterPacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open GSWQuadraticPreimageGSW
open RoundTriangle (maskWidth tail)
open WordPacking (digit)
open PackedTriangle (Matches Plan Ready)

/-! ## A square block size with enough slots at native modulus -/

section

variable (u : AnchoredHint.Range) (k : ℕ)
local notation "d" => u.dim k
local notation "κ" => scale k
local notation "W" => width k
local notation "w" => maskWidth k

def useDim : DimFamily where
  len := u.dim
  upper := u.upper
  lower i hi := by
    have hv : 2 ≤ i := by unfold atRoot at hi; omega
    rw [NativeTriangle.dim_eq i hi]
    apply le_trans _ (u.lower i)
    unfold scale PrecisionGates.twoWidths
    nlinarith

def side := max 1 (Nat.sqrt (κ/4))

theorem pos : 0 < side k := by unfold side; omega

def groups := (d + side k - 1) / side k

local notation "a" => side k
local notation "g" => groups u k

theorem area (hk : 3 ≤ k) : 4*(a*a) ≤ κ := by
  have h : 0 < κ/4 := by unfold scale; omega
  rw [side,max_eq_right (Nat.sqrt_pos.mpr h)]
  have hh := Nat.sqrt_le (κ/4)
  omega

theorem entire : κ ≤ 16*(a*a) := by
  have hh := Nat.lt_succ_sqrt (κ/4)
  have h : (κ/4).sqrt.succ ≤ 2*a := by unfold side; omega
  have ht := hh.trans_le (Nat.mul_le_mul h h)
  rw [show 2*a*(2*a) = 4*(a*a) by ring] at ht
  omega

theorem short (hk : 25 ≤ k) : w ≤ 4*κ := by
  unfold maskWidth
  rw [RoundTriangle.twice]
  unfold tail scale
  have hh := Nat.sqrt_le k
  nlinarith [sq_nonneg (k.sqrt - 3 : ℤ)]

theorem fits (hk : 25 ≤ k) : w*(a*a) ≤ W := by
  change _ ≤ κ^2
  nlinarith [Nat.mul_le_mul_right (a*a) (short k hk),
    Nat.mul_le_mul_left κ (area k (by omega))]

theorem room : d ≤ g*a := by
  have ht := Nat.div_add_mod (d+a-1) a
  have hs := Nat.mod_lt (d+a-1) (pos k)
  unfold groups
  rw [Nat.mul_comm]
  omega

theorem compact : g ≤ d := by
  rw [groups,Nat.div_le_iff_le_mul (pos k)]
  have ht := Nat.le_mul_of_pos_right d (pos k)
  omega

def split : Fin d ↪ Fin g × Fin a :=
  (Fin.castLEEmb (room u k)).trans finProdFinEquiv.symm.toEmbedding

end

/-! ## A concrete quadratic matrix of tags in fewer wide samples -/

section

variable (u : AnchoredHint.Range) (k : ℕ)
local notation "d" => u.dim k
local notation "κ" => scale k
local notation "W" => width k
local notation "p" => 2^(maskWidth k)
local notation "q" => modulus k
local notation "b" => scale k + atRoot k + tail k
local notation "a" => side k
local notation "g" => groups u k
local notation "m" => useDim u

theorem side_le : a ≤ d := by
  refine le_trans ?_ (u.lower k)
  have hv := Nat.sqrt_le_self (κ/4)
  unfold side scale PrecisionGates.twoWidths at *
  have hh : (k+1) ≤ (k+1)^2 := Nat.le_self_pow (by decide) _
  omega

theorem samples : κ*(g*g) ≤ 64*(d*d) := by
  have hl : g*a ≤ 2*d :=
    (Nat.div_mul_le_self (d+a-1) a).trans (by have := side_le u k; omega)
  calc
    _ ≤ 16*(a*a)*(g*g) := Nat.mul_le_mul_right _ (entire k)
    _ = 16*(g*a)*(g*a) := by ring
    _ ≤ 16*(2*d)*(2*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hl) hl
    _ = _ := by ring

noncomputable def scheme : Plan m k where
  samples := g*g
  depth := a*a
  slots := placement (split u k) (split u k)
  tag := tag q (-(2^b) : ZMod p) (split u k) (split u k)

theorem well_formed (hk : 25 ≤ k) : Ready m k (scheme u k) := by
  refine ⟨fits k hk,valid ?_ b (split u k) (split u k)⟩
  rw [show q = 2^W by unfold modulus; rfl,← pow_mul]
  exact pow_dvd_pow _ (fits k hk)

theorem ready : ∀ᶠ i in atTop, Ready m i (scheme u i) :=
  (eventually_ge_atTop 25).mono (fun i hi ↦ well_formed u i hi)

theorem security (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (PackedTriangle.bias m i (scheme u i)
        (PackedTriangle.observer m i (scheme u i) (D i)))) :=
  PackedTriangle.circular_iff m (scheme u) (ready u) hl

theorem sufficient (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, PackedTriangle.Input m i (scheme u i) → ProbComp Bool),
      (∀ᶠ i in atTop, Mixture (PackedTriangle.signals m i (scheme u i)) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (PackedTriangle.bias m i (scheme u i) (F i)))) :
    Circular :=
  PackedTriangle.sufficient m (scheme u) (ready u) hl hs

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterPacking
