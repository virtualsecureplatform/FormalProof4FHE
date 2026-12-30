import FormalProof4FHE.LWE.GSWOneCircularSeedRepairSecurity

/-! # Completing marked columns without changing the seed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IncidentRepair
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

open FreeSet (aux)

open SeedEnvelope (original)

open FirstMask (draw)

open SeedTransform (Both)

open SeedRepair (Cylinder)

/-! ## Filling the omitted products of a marked table -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "p" => modulus (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "Tags" => Fin (Nat.choose (aux k) 2) → Option Bool

def contribution (m : Tags) (s : Ks) : Ys := fun c ↦
  if m c = none then Triangle.signal b s c else 0

def charge (i j : I) (r : Ks) : I → ZMod p :=
  Pi.single j (H * binaryEmbed r i)

def patch (m : Tags) (r : Ks) : As := Matrix.of fun i c ↦
  (if m c = some true then charge k (Half.pair c).1 (Half.pair c).2 r i else 0) +
  (if m c = some false then charge k (Half.pair c).2 (Half.pair c).1 r i else 0)

def Pays (m : Tags) (s : Ks) (U : Finset I) :=
  ∀ c, (m c = some true → s (Half.pair c).2 = true → (Half.pair c).1 ∈ U) ∧
       (m c = some false → s (Half.pair c).1 = true → (Half.pair c).2 ∈ U)

theorem cancel (i j : I) (s r : Ks) (he : s j = true → r i = s i) :
    binaryEmbed s ⬝ᵥ charge k i j r + -(H * binaryEmbed s i * binaryEmbed s j) = 0 := by
  rw [charge,dotProduct_single]
  by_cases hj : s j = true
  · simp only [binaryEmbed,he hj]
    ring
  simp [binaryEmbed,hj]

theorem identity (m : Tags) (s r : Ks) {U : Finset I}
    (hu : Pays k m s U) (hr : ∀ i ∈ U, r i = s i) :
    binaryEmbed s ᵥ* patch k m r + Triangle.signal b s = contribution k m s := by
  funext c
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  specialize hu (Triangle.rank i j hij)
  rw [Half.pair_rank] at hu
  rw [Pi.add_apply,vecMul_apply,Triangle.signal_rank]
  rw [show (patch k m r).col (Triangle.rank i j hij) =
    fun x ↦ patch k m r x (Triangle.rank i j hij) from rfl]
  rcases hc : m (Triangle.rank i j hij) with _|u
  · simp [patch,contribution,hc,Triangle.signal_rank]
  cases u
  · have he := cancel k j i s r fun h ↦ hr j (hu.2 hc h)
    rw [mul_right_comm H (binaryEmbed s j)] at he
    simpa [patch,contribution,hc,Half.pair_rank] using he
  simpa [patch,contribution,hc,Half.pair_rank] using
    cancel k i j s r (fun h ↦ hr i (hu.1 hc h))

end

/-! ## Exact restoration at the original seed -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "p" => modulus (FreeSet.index k)
local notation "reduce₀" => NativeTriangle.low (IntervalTriangle.small_split k)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "Tags" => Fin (Nat.choose (aux k) 2) → Option Bool

def apply (Z : Tr → Tr) (L : Tr → Tags) (r : Ks) (X : Tr) : Tr :=
  ((Z X).1 + patch k (L X) r,(Z X).2)

def Partial (z : ℕ) (Z : Tr → Tr) (L : Tr → Tags) (X : Tr) :=
  ∃ (U : Finset I) (s : Ks) (f : Ys), U.card ≤ PrecisionBudget.span k * z ∧
    Pays k (L X) s U ∧ (∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) ∧
      draw s (f + contribution k (L X) s) (Z X).1 = Z X

theorem restore {z : ℕ} {Z : Tr → Tr} {L : Tr → Tags} {X : Tr}
    (h : Partial k z Z L X) : Cylinder k z (apply k Z L) X := by
  obtain ⟨U,s,f,hU,hu,hf,he⟩ := h
  refine ⟨U,s,hU,fun r hr ↦ ⟨s,f,hf,?_⟩⟩
  refine Prod.ext rfl ?_
  have hy := congrArg Prod.snd he
  simp only [draw,apply,vecMul_add] at hy ⊢
  rw [← hy,← identity k _ _ r hu hr]
  abel

theorem low_height : reduce₀ H = 0 := by
  have he : v ∣ 2^b := pow_dvd_pow 2 (by omega)
  rw [← Nat.cast_ofNat (R := ZMod p) («n» := 2),← Nat.cast_pow,map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact he

theorem low_patch (m : Tags) (r : Ks) (i : I) (c : Col) :
    reduce₀ (patch k m r i c) = 0 := by
  simp only [patch,Matrix.of_apply,charge,Pi.single_apply]
  split_ifs <;> simp [low_height]

theorem keeps (Z : Tr → Tr) (L : Tr → Tags) (r : Ks) (X : Tr) :
    Both k (apply k Z L r X) (Z X) := by
  refine ⟨fun i c ↦ ?_,fun _ ↦ rfl⟩
  simp [apply,low_patch]

end

end FormalProof4FHE.LWE.GSWOneCircular.IncidentRepair
