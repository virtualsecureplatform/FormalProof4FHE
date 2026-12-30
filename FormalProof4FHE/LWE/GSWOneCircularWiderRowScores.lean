import FormalProof4FHE.LWE.GSWOneCircularWiderRowLift

/-! # Control of translated conditional readers at two moduli -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WiderRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (test)
open RecycleVariance (error)
open FreeSet (aux)

open TriangleShuffle (reader)

open RadixDrift (assemble)

open NativeSpread (SmallCost)
open Tangent.Clique.Direct.Flip.Original (size)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (firstCols)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi extra)

open HintPrefix (piece)

open PrefixPrivacy (signal)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

/-! ## The score at a smaller modulus for each fixed secret -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "Read" => OneSquare.Input k → ProbComp Bool
local notation "A₀" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (aux k * aux k)

open PrefixLists (wide packed key)
variable (j : ℕ)
local notation "q₀" => modulus (FreeSet.index j)
local notation "w₀" => width (FreeSet.index j)
local notation "t" => 2^(width (FreeSet.index k) - width (FreeSet.index j))
local notation "chi₀" => narrow (FreeSet.index j)
local notation "B₀" => narrowPrecision (FreeSet.index j)
local notation "Smaller" => BatchTranscript (ZMod (modulus (FreeSet.index j))) (aux k) (aux k * aux k)

theorem scale (hw : w₀ ≤ w) : p = t*q₀ := by
  rw [OneSquare.modulus_eq,OneSquare.modulus_eq j,← pow_add,Nat.sub_add_cancel hw]

def radius := d+(t+t*B₀+d*t)+1

noncomputable def error := Reduction.loss L S R (radius k j)

def test (U : A₀) (F : Read) (X : Smaller) : ProbComp Bool :=
  reader t U (PrefixLists.simulate k F) X

noncomputable def bias (U : A₀) (s : Ks) (F : Read) :=
  |score (Tangent.Twin.fixed chi₀ L s) (test k j U F) - score ($ᵗ Smaller) (test k j U F)|

theorem clean (hw : w₀ ≤ w) (U : A₀) (F : Read) :
    score ($ᵗ Smaller) (test k j U F) = score ($ᵗ (OneSquare.Input k)) F := by
  unfold test PrefixLists.simulate
  rw [WiderRow.fair (scale k j hw),RadixDrift.uniform (show Q=p^L by rfl),HighWord.uniform]

theorem distance (hw : w₀ ≤ w) (r : ℕ) (s : Ks) (U : A₀)
    (hu : signal (-H) r s = binaryEmbed s ᵥ* U) (F : Read) :
    |packed k r s F - score (Tangent.Twin.fixed chi₀ L s) (test k j U F)| ≤ error k j := by
  have hh : assemble Q (binaryEmbed s ᵥ* U) = piece k r s := by
    rw [← hu]
    exact congrFun (PrefixPrivacy.digits k r) s
  unfold PrefixLists.packed
  rw [← hh]
  exact compare (scale k j hw) (show Q=p^L by rfl) S R chi₀
    (narrow_support_bound (FreeSet.index j)) s U (extra F)

theorem deviation (hw : w₀ ≤ w) (hd : 3 ≤ d) (r : ℕ) (s : Ks) (U : A₀)
    (hu : signal (-H) r s = binaryEmbed s ᵥ* U) (F : Read) :
    PrefixLists.discrepancy k r s F ≤ (ProductBaseline.err k + error k j) + bias k j U s F := by
  unfold PrefixLists.discrepancy bias
  rw [clean k j hw]
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add (PrefixLists.high k hd r s F)
      (distance k j hw r s U hu F))) le_rfl)

end

/-! ## The circuit budget after lifting and restricting the secret -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "Read" => OneSquare.Input k → ProbComp Bool
local notation "A₀" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (aux k * aux k)

open PrefixLists (wide packed key)
variable (j : ℕ)
local notation "q₀" => modulus (FreeSet.index j)
local notation "w₀" => width (FreeSet.index j)
local notation "t" => 2^(width (FreeSet.index k) - width (FreeSet.index j))
local notation "chi₀" => narrow (FreeSet.index j)
local notation "T" => count j
local notation "u" => aux j

noncomputable def budget (P : Polynomial ℕ) := PrefixPrivacy.budget P

theorem size (hw : w₀ ≤ w) (U : A₀) (P : Polynomial ℕ) {F : Read}
    (hf : Mixture (OneSquare.signals k) F (P.eval k)) :
    Mixture (batch q₀ d L w₀) (test k j U F)
      ((d+1)*L*w*adder w+(RadixDrift.cost d (w*L)+P.eval k)) := by
  have ht := RadixDrift.simulate_size (OneSquare.modulus_eq k)
    (show Q=p^L by rfl) S R _ (OneSquare.put k hf)
  have hi : w - w₀ + w₀ = w := Nat.sub_add_cancel hw
  have hh := WiderRow.cost (show t = 2^(w-w₀) by rfl) (OneSquare.modulus_eq j) (scale k j hw) U
    (F := RadixDrift.simulate S R (extra F)) (b := RadixDrift.cost d (w*L)+P.eval k)
  rw [hi] at hh
  exact hh ht

theorem gate_bound (hw : w₀ ≤ w) (hj : T ≤ M) (P : Polynomial ℕ) :
    (d+1)*T*w₀*adder w₀+((d+1)*L*w*adder w+(RadixDrift.cost d (w*L)+P.eval k)) ≤
      (budget P).eval k := by
  refine le_trans ?_ (PrefixPrivacy.price k P)
  unfold adder
  gcongr

theorem block (hw : w₀ ≤ w) (hm : L ≤ T) (hj : T ≤ M)
    {r : ℕ} (hr : r+u=d) (b : Bits r) (U : A₀) (P : Polynomial ℕ)
    {F : Read} (hf : Mixture (OneSquare.signals k) F (P.eval k))
    {δ : ℝ} (hc : SmallCost q₀ u T w₀ ((budget P).eval k) chi₀ δ) :
    (𝔼 x, bias k j U (key k hr b x) F) ≤ δ := by
  have hs := size k j hw U P hf
  have ht := NativeCoupled.compose _ (PackedOrdinary.wires hm) hs
  rw [zero_add] at ht
  have he := BlockLWE.block chi₀ (PrefixPrivacy.split hr) (OneSquare.modulus_eq j) b ht
    (δ := δ) (fun f h ↦ hc f (h.budget (gate_bound k j hw hj P)))
  change (𝔼 x, |score (Tangent.Twin.fixed chi₀ T (key k hr b x)) (test k j U F ∘ firstCols hm) -
    score ($ᵗ BatchTranscript (ZMod q₀) d T) (test k j U F ∘ firstCols hm)|) ≤ δ at he
  simp only [PackedOrdinary.ordinary,PackedOrdinary.fair] at he
  exact he

end

end FormalProof4FHE.LWE.GSWOneCircular.WiderRow
