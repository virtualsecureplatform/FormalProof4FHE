import FormalProof4FHE.LWE.GSWOneCircularPrefixPrivacyReduction

/-! # Privacy through a growing prefix of the hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrefixPrivacy
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open FreeSet (aux rounds)

open RadixDrift (assemble)

open NativeSpread (SmallCost)
open Tangent.Clique.Direct.Flip.Original (size)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open HighWord (hi extra)

open SquarePad (mixHint)

open HintPrefix (piece diff portion Reads)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## One scalar comparison under the shorter ordinary assumption -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)
local notation "chi" => narrow (FreeSet.index k)

theorem digits (r : ℕ) :
    (fun s : Ks ↦ assemble Q (signal (-H) r s)) = piece k r := by
  funext s
  rw [signal,piece,assemble,OuterPacking.integer,Nat.cast_mul,Nat.cast_mul]

noncomputable def budget (P : Polynomial ℕ) :=
  queryPoly (queryPoly (ProductBaseline.budget P))

theorem price (P : Polynomial ℕ) :
    (d+1)*M*w*adder w+((d+1)*L*w*adder w+(RadixDrift.cost d (w*L)+P.eval k)) ≤
      (budget P).eval k := by
  exact (Nat.add_le_add_left (Nat.add_le_add_left (ProductBaseline.gates k P) _ |>.trans
    (BlockLWE.overhead k _ (ProductBaseline.room k))) _).trans
    (BlockLWE.overhead k _ le_rfl)

theorem finite (P : Polynomial ℕ) {r u : ℕ} (hr : r+u=d)
    {F : OneProduct.Input k → ProbComp Bool} (hf : Mixture (OneProduct.signals k) F (P.eval k))
    {δ : ℝ} (hc : SmallCost p u M w ((budget P).eval k) chi δ) :
    diff k r F ≤ ProductBaseline.err k + δ := by
  have hp := OneSquare.modulus_eq k
  have hq : Q = p^L := rfl
  have h₁ := RadixDrift.compare hq S R chi (signal (-H) r)
    (narrow_support_bound (FreeSet.index k)) F
  rw [digits] at h₁
  have h₂ := block chi hp (ProductBaseline.room k) hr (-H)
    (RadixDrift.simulate_size hp hq S R F hf) (δ := δ)
    (fun f h ↦ hc f (h.budget (price k P)))
  rw [RadixDrift.uniform hq] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end

/-! ## Statistical costs and asymptotic prefix privacy -/

section

variable {U r : ℕ → ℕ}

def ReadsAt (k n : ℕ) (F : SquarePad.Input k → ProbComp Bool) :=
  ∃ h : n ≤ aux k, Reads k (portion k h) F

theorem packed (hl : OuterLWE.Secure FreeSet.index U)
    (hs : ∀ᶠ i in atTop, r i + U i = aux i)
    (P : Polynomial ℕ) (F : OneProduct.Readers) (hf : OneProduct.Efficient P F) :
    negligible (fun i ↦ ENNReal.ofReal (diff i (r i) (F i))) := by
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index U hl (budget P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ProductBaseline.small hd)
  filter_upwards [hs] with i hi
  exact ENNReal.ofReal_le_ofReal (finite i P hi (hf i) (hc i))

theorem secure (hl : OuterLWE.Secure FreeSet.index U)
    (hs : ∀ᶠ i in atTop, r i + U i = aux i)
    (P : Polynomial ℕ) (F : SquarePad.Readers) (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, ReadsAt i (r i) (F i)) : SquarePad.Near F := by
  have h := SquarePad.mix_size P F hf
  have hp := packed hl hs (SquarePad.expense+P) (fun i ↦ extra (mixHint i (F i)))
    (fun i ↦ OneSquare.put i (h i))
  refine (ActiveSet.negligible_iff ProductBaseline.small ?_).mpr hp
  filter_upwards [OneSquare.large,hg] with i hi he
  obtain ⟨hr,hg⟩ := he
  exact HintPrefix.compare i hi hr _ hg

theorem size (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    SquarePad.Efficient (SquarePad.expense+NativeTriangle.budget P)
      (fun i ↦ SquarePad.read i (F i)) :=
  SquarePad.undo_size _ _ fun i ↦ OneSquare.get i (OneProduct.efficient i P _ (hf i))

theorem compiled (hl : OuterLWE.Secure FreeSet.index U)
    (hs : ∀ᶠ i in atTop, r i + U i = aux i)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hg : ∀ᶠ i in atTop, ReadsAt i (r i) (SquarePad.read i (F i))) :
    DigitSlice.Secure noise F := by
  have hh := BlockLWE.larger hl (hs.mono fun _ h ↦ by omega)
  exact (SquarePad.compiled hh P F hf).mpr (secure hl hs _ _ (size P F hf) hg)

end

/-! ## A vanishing fraction of undisclosed digits -/

section

def remaining (k : ℕ) := width (FreeSet.index k)

def shownRows (k : ℕ) := aux k - remaining k

theorem partition : ∀ᶠ i in atTop, shownRows i + remaining i = aux i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 1)] with i hi
  unfold shownRows
  apply Nat.sub_add_cancel
  exact Nat.le_mul_of_pos_left _ (show 0 < 2*rounds i by omega)

theorem almost (hl : OuterLWE.Secure FreeSet.index remaining)
    (P : Polynomial ℕ) (F : SquarePad.Readers) (hf : SquarePad.Efficient P F)
    (hg : ∀ᶠ i in atTop, ReadsAt i (shownRows i) (F i)) :
    SquarePad.Near F :=
  secure hl partition P F hf hg

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)

def bits (r : ℕ) := w*(L+r*d)

theorem length (r : ℕ) : Q*p^(r*d) = 2^(bits k r) := by
  unfold bits
  rw [← pow_add,OneSquare.modulus_eq,pow_mul]

theorem missing (hr : shownRows k + remaining k = d) :
    4*rounds k * (bits k d - bits k (shownRows k)) = bits k d := by
  have he : bits k d = bits k (shownRows k) + w * (remaining k * d) := by
    unfold bits
    rw [← Nat.mul_add w,Nat.add_assoc (d*d),← Nat.add_mul (shownRows k) (remaining k),hr]
  have ht : bits k d - bits k (shownRows k) = w * (remaining k * d) :=
    by omega
  rw [ht]
  unfold bits remaining FreeSet.aux
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.PrefixPrivacy
