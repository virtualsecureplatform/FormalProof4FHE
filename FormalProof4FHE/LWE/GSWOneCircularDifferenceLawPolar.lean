import FormalProof4FHE.LWE.GSWOneCircularDifferencePricePair
import FormalProof4FHE.LWE.GSWOneCircularNativeHalfError

/-! # Polarization and entrywise division in the original GSW layout -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open NativeDouble (noise)

/-! ## Polarization for all columns in the mixed GSW layout -/

section

open GSWBinaryRandomization (Shape Monomial monomialValue)
variable {n m : ℕ} {T : Type} [CommRing T]
local notation "Key" => Fin n → T
local notation "Mat" => Matrix (Fin n) (Fin m) T

def gradient (u : Key) : Monomial n → (Key)
  | .zero => 0
  | .linear i => Pi.single i 2
  | .quadratic i j => Pi.single i (u j) + Pi.single j (u i)

theorem single (s r : Key) (c : Monomial n) :
    monomialValue c s - monomialValue c r =
      s ⬝ᵥ gradient (s+r) c - monomialValue c (s+r) := by
  cases c <;> simp [monomialValue,gradient,dotProduct_add,dotProduct_single] <;> ring

def slope (h : Shape n m) (w : Fin m → T) (u : Key) : Mat :=
  Matrix.of fun i j ↦ w j * gradient u (h j) i

theorem polar (h : Shape n m) (w : Fin m → T) (s r : Key) :
    GSWBinaryRandomization.signal h w s - GSWBinaryRandomization.signal h w r =
      s ᵥ* slope h w (s+r) - GSWBinaryRandomization.signal h w (s+r) := by
  funext j
  simp only [GSWBinaryRandomization.signal,Pi.sub_apply,← mul_sub,single]
  rw [mul_sub]
  congr 1
  simp only [vecMul,dotProduct,slope,of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end

/-! ## Remainders in polarization at the native modulus -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => Bits (dimension k)
local notation "Vec" => Fin (dimension k) → ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "b" => GSWOneCircular.weight k
local notation "pub" => publicSamples k
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "mag" => LatticeCrypto.centeredRepr

def value (u : Vec) : Body :=
  GSWBinaryRandomization.signal (shape (native k) N pub)
    (GSWMixedStoredView.weight (native k) N pub) u

def coefficients (u : Vec) : Mask :=
  slope (shape (native k) N pub) (GSWMixedStoredView.weight (native k) N pub) u

def shift (u : Vec) : Mask := Matrix.of fun i j ↦ NativeHalf.half (coefficients k u i j)

def remainder (u : Vec) : Mask := Matrix.of fun i j ↦ ↑(NativeHalf.low (coefficients k u i j))

def bits (v : Body) : Body := fun j ↦ ↑(NativeHalf.low (v j))

def halves (v : Body) : Body := fun j ↦ NativeHalf.half (v j)

theorem split (v : Body) : halves k v + halves k v + bits k v = v := by
  funext j
  simp only [halves,bits,Pi.add_apply]
  rw [← two_mul,NativeHalf.twice_half]

theorem divide (u : Vec) :
    coefficients k u = shift k u + shift k u + remainder k u := by
  ext i j
  simp only [shift,remainder,Matrix.add_apply,of_apply,← two_mul,NativeHalf.twice_half]

theorem signal (s r : K) :
    Q s - Q r = binaryEmbed s ᵥ* coefficients k (total k s r) - value k (total k s r) :=
  polar _ _ _ _

theorem small (s : K) (u : Vec) (j : Fin M) :
    (mag ((binaryEmbed s ᵥ* remainder k u) j)).natAbs ≤ N := by
  refine (HelperEntropy.inner_bound s (remainder k u) 1 ?_ j).trans (Nat.mul_one _).le
  intro i l
  exact (centeredRepr_natCast_natAbs_le _).trans (by unfold NativeHalf.low; omega)

/-- Displacement absorbed by one of the two independent fresh error vectors. -/
def discrepancy (s : K) (u : Vec) (v f : Body) : Body :=
  f + f + bits k v - binaryEmbed s ᵥ* remainder k u

def cost : ℕ := b + b + 1 + N

theorem narrow (hk : atRoot k ≤ k) (s : K) (u : Vec) (v f : Body)
    (hf : f ∈ support (ProbComp.sampleIID M (noise k))) (j : Fin M) :
    (mag (discrepancy k s u v f j)).natAbs ≤ cost k := by
  have h : NativeDouble.radius k ≤ b :=
    (Nat.le_mul_of_pos_left _ (show 0 < NativePad.base k by unfold NativePad.base; positivity)).trans
      (NativeDouble.enough k hk)
  have he := (NativeDouble.supported k f hf j).trans h
  simp only [discrepancy,Pi.sub_apply,Pi.add_apply,cost]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ?_ (small k s u j))
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add he he)
  exact (centeredRepr_natCast_natAbs_le _).trans (by unfold NativeHalf.low; omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.DifferenceLaw
