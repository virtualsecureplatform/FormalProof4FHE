import FormalProof4FHE.LWE.GSWOneCircularHintExtractLabel

/-! # The full lower hint and a short label of the entire hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintExtract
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

open TriangleCenter (yes)
open FreeSet (aux)

open WordPacking (digit)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi)

open OneSquare (coefficient)

open SquarePad (pad)

/-! ## The random upper hint and the random lower noise fill the ring -/

section
variable {q : ℕ} [NeZero q]

theorem reduce (c : ℕ) (y : ZMod (q^2)) :
    HighWord.lo (pad c y) = pad c (HighWord.lo y) := by
  let f := ZMod.castHom (show q ∣ q^2 by simp [sq]) (ZMod q)
  have he (x : ZMod (q^2)) : HighWord.lo x = f x := by
    unfold f
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    simp [HighWord.lo,digit]
  rw [he,he,pad,pad,map_add,map_mul,map_pow,map_natCast]

def words : ZMod q × ZMod q ≃ ZMod (q^2) where
  toFun x := HighWord.join x.1 x.2
  invFun y := (HighWord.lo y,hi y)
  left_inv x := by simp [HighWord.lo_join,HighWord.hi_join]
  right_inv := HighWord.join_parts

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

def offset (l z : ZMod Q) (s : Ks) (y : ZMod Q × ZMod Q) : G :=
  pad (coefficient k) (HighWord.join l y.1 + OneSquare.linear k s) + HighWord.join y.2 z

theorem injective (l z : ZMod Q) (s : Ks) : Function.Injective (offset k l z s) := by
  rintro ⟨u,x⟩ ⟨v,y⟩ h
  have he := congrArg HighWord.lo h
  simp only [offset,HighWord.lo_add,reduce,HighWord.lo_join] at he
  have hxy : x = y := add_left_cancel he
  subst y
  have hp := add_right_cancel h
  have h₁ := (SquarePad.shufflePad k).injective hp
  have hu := add_right_cancel h₁
  exact Prod.ext (by simpa only [HighWord.hi_join] using congrArg hi hu) rfl

noncomputable def law (l z : ZMod Q) (s : Ks) : (ZMod Q × ZMod Q) ≃ G :=
  Equiv.ofBijective (offset k l z s) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective k l z s,Fintype.card_congr words⟩)

end

/-! ## Information bound at each fixed lower hint and upper noise -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Latent" => Bits (aux k) ×
  ZMod ((modulus (FreeSet.index k))^(aux k * aux k)) ×
  ZMod ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Observe" => SquarePad.Input k → ProbComp Bool

noncomputable def value (l z : ZMod Q) (F : Observe) :=
  𝔼 i : Latent, 𝔼 a, yes (F (HighWord.join l i.2.1,a,combineRow (offset k l z) a i))

noncomputable def target (l : ZMod Q) (F : Observe) :=
  𝔼 u, 𝔼 a, 𝔼 y, yes (F (HighWord.join l u,a,y))

theorem exact_low (l z : ZMod Q) (s : Ks) (K : OneSquare.Input k → ProbComp Bool) :
    (𝔼 x, 𝔼 a, yes (K (a,combineRow (offset k l z) a (s,x)))) =
    𝔼 a, 𝔼 y, yes (K (a,y)) := by
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  exact Fintype.expect_equiv ((law k l z s).trans (Equiv.addLeft (binaryEmbed s ⬝ᵥ a)))
    _ _ fun _ ↦ rfl

variable {J : Type} [Fintype J]

def Uses (F : Observe) (g : G → J) :=
  ∃ K : ZMod Q → J → OneSquare.Input k → ProbComp Bool,
    ∀ h X, F (h,X) = K (HighWord.lo h) (g h) X

theorem priced (l z : ZMod Q) (F : Observe) (g : G → J) (hf : Uses k F g) :
    |value k l z F - target k l F| ≤ Real.sqrt (Fintype.card J / (2:ℝ)^d) / 2 := by
  obtain ⟨K,hK⟩ := hf
  have h := side _ (universal (offset k l z) (injective k l z))
    (fun i ↦ g (HighWord.join l i.2.1)) (K l)
  have hc : (Fintype.card J:ℝ) * Fintype.card G / Fintype.card (Latent) =
      (Fintype.card J:ℝ) / (2:ℝ)^d := by
    simp only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      ZMod.card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hq : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
    field_simp
  rw [hc] at h
  simp only [value,target,hK,HighWord.lo_join]
  convert h using 3
  simp only [NativePad.avg_prod,Fintype.expect_const]

end

end FormalProof4FHE.LWE.GSWOneCircular.HintExtract
