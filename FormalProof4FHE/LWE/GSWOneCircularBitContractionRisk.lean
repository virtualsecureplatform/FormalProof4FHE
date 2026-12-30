import FormalProof4FHE.LWE.GSWOneCircularBitContractionInput

/-! # Additive loss for composing fresh bit contractions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BitContraction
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

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (table)

open OnePairPhase (error)

open PublicRefresh (row put withRow)

open RefreshTrace (vary)

open RefreshTrace (other commute)

/-! ## Composition using one reserved ordinary zero sample -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def Ignores (l : Col) (F : Map) := ∀ X Y, F (put k l X Y) = F X

def follow (c l : Col) (m : ℕ) (u : Coin m) (G : Map) (X : Tr) :=
  withRow k c X G (row k c X + row k l X + dither k m u)

def join (c l : Col) (m : ℕ) (u : Coin m) (F G : Map) (X : Tr) :=
  follow k c l m u G (put k c X (F X))

theorem joined {c l : Col} (h : l ≠ c) (m : ℕ) (u : Coin m) (F G : Map) (X : Tr) :
    join k c l m u F G X = withRow k c X G (F X + row k l X + dither k m u) := by
  simp only [join,follow,PublicRefresh.withRow_put,PublicRefresh.read,other k h]

theorem call {c l : Col} (h : l ≠ c) (m : ℕ) (u : Coin m) (F G : Map)
    (X : Tr) (Y : Row) :
    withRow k c X (join k c l m u F G) Y =
      withRow k c X G (withRow k c X F Y + row k l X + dither k m u) := by
  rw [withRow,joined k h,PublicRefresh.withRow_put,other k h]
  rfl

theorem unchanged {c l : Col} (h : l ≠ c) {F : Map} (hf : Ignores k l F)
    (X : Tr) (V : Row) : withRow k c (put k l X V) F = withRow k c X F := by
  funext Y
  simp only [withRow,commute k h,hf _ _]

theorem preserves {c l j : Col} (h : l ≠ c) (hc : j ≠ c) (hl : j ≠ l)
    {F G : Map} (hf : Ignores k j F) (hg : Ignores k j G) (m : ℕ) (u : Coin m) :
    Ignores k j (join k c l m u F G) := by
  intro X Y
  rw [joined k h,joined k h,unchanged k hc hg,hf _ _,other k hl.symm]

theorem update {c l : Col} (h : l ≠ c) {F G : Map} (hf : Ignores k l F)
    (hg : Ignores k l G) (m : ℕ) (u : Coin m) (X : Tr) (Y V : Row) :
    withRow k c (put k l X V) (join k c l m u F G) Y =
      withRow k c X G (withRow k c X F Y + V + dither k m u) := by
  rw [call k h,unchanged k h hg,unchanged k h hf,PublicRefresh.read]

end

/-! ## One added stage at a fixed ordinary table -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

theorem draw_bound {c l : Col} (h : l ≠ c) {F G : Map}
    (hf : Ignores k l F) (hg : Ignores k l G) {r m b : ℕ} (hm : r ≤ 12*m)
    (hb : b+B+m ≤ r) (e : ℕ) (s : Ks) (X : Tr) (hx : X ∈ support (trial s))
    (Y : Row) (x : Bool) :
    (𝔼 a : A₀, 𝔼 u : Coin m, missAt k e s x
      (withRow k c (vary k s l a X) (join k c l m u F G) Y)) ≤
      missAt k b s x (withRow k c X F Y) + 24 * errorAt k r e s (withRow k c X G) := by
  simp only [vary,update k h hf hg]
  exact one k hm hb e s x _ _ (SmudgedRow.zero k s l hx) _

theorem table_bound {c l : Col} (h : l ≠ c) {F G : Map}
    (hf : Ignores k l F) (hg : Ignores k l G) {r m b : ℕ} (hm : r ≤ 12*m)
    (hb : b+B+m ≤ r) (r₀ e : ℕ) (s : Ks) (X : Tr) (hx : X ∈ support (trial s)) :
    (𝔼 a : A₀, 𝔼 u : Coin m, errorAt k r₀ e s
      (withRow k c (vary k s l a X) (join k c l m u F G))) ≤
      errorAt k r₀ b s (withRow k c X F) + 24 * errorAt k r e s (withRow k c X G) := by
  let H := fun (v : Draw k r₀) (a : A₀) (u : Coin m) ↦ missAt k e s v.2.1
    (withRow k c (vary k s l a X) (join k c l m u F G) (sample k r₀ s v))
  have he : (𝔼 a, 𝔼 u, 𝔼 v, H v a u) = 𝔼 v, 𝔼 a, 𝔼 u, H v a u := by
    conv_rhs => rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun _ _ ↦ ?_
    rw [Finset.expect_comm]
  have ht := Finset.expect_le_expect (s := Finset.univ) fun v _ ↦
    draw_bound k h hf hg hm hb e s X hx (sample k r₀ s v) v.2.1
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ht
  exact he.le.trans ht

end

/-! ## Composition adds error only for the new stage -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

noncomputable def conditional (c : Col) (r e : ℕ) (F : Map) (s : Ks) :=
  expectation (trial s) fun X ↦ errorAt k r e s (withRow k c X F)

noncomputable def risk (c : Col) (r e : ℕ) (F : Map) :=
  𝔼 s, conditional k c r e F s

theorem identity (c : Col) (F : Map) :
    risk k c (SmudgedRow.tolerance k) E₀ F = AverageRefresh.risk k c F := rfl

theorem per_secret {c l : Col} (h : l ≠ c) {F G : Map}
    (hf : Ignores k l F) (hg : Ignores k l G) {r m b : ℕ} (hm : r ≤ 12*m)
    (hb : b+B+m ≤ r) (r₀ e : ℕ) (s : Ks) :
    (𝔼 u : Coin m, conditional k c r₀ e (join k c l m u F G) s) ≤
      conditional k c r₀ b F s + 24 * conditional k c r e G s := by
  have ht := AverageRefresh.integrate (trial s)
    (fun X hx ↦ table_bound k h hf hg hm hb r₀ e s X hx)
  have he (a : A₀) (u : Coin m) :
      (expectation (trial s) fun X ↦ errorAt k r₀ e s
        (withRow k c (vary k s l a X) (join k c l m u F G))) =
      conditional k c r₀ e (join k c l m u F G) s :=
    AverageRefresh.law k s l a (fun X ↦ errorAt k r₀ e s (withRow k c X (join k c l m u F G)))
  simp only [AverageRefresh.exchange,he,Finset.expect_const Finset.univ_nonempty,
    expectation_add,expectation_const_mul] at ht
  exact ht

theorem compose {c l : Col} (h : l ≠ c) {F G : Map}
    (hf : Ignores k l F) (hg : Ignores k l G) {r m b : ℕ} (hm : r ≤ 12*m)
    (hb : b+B+m ≤ r) (r₀ e : ℕ) :
    ∃ u : Coin m, risk k c r₀ e (join k c l m u F G) ≤
      risk k c r₀ b F + 24 * risk k c r e G := by
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ
    (fun u ↦ risk k c r₀ e (join k c l m u F G)) Finset.univ_nonempty
  refine ⟨u,(Finset.le_expect Finset.univ_nonempty hu).trans ?_⟩
  unfold risk
  rw [Finset.expect_comm,Finset.mul_expect,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ per_secret k h hf hg hm hb r₀ e s

end

end FormalProof4FHE.LWE.GSWOneCircular.BitContraction
