import FormalProof4FHE.LWE.GSWOneCircularDigitOwnerComparison

/-! # Security against protocols across an owner row and one binary column -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open GSWQuadraticPreimageGSW
open NativeParity (offset offset_run)
open IntervalBits (frame mass out)
open NativeDiagonal (energy energy_mean)
open NativeFixedBody (patch relocate)
open DigitSlice (maskAt addAt draw slice weight avg layer layer_half
  coefficient half_energy shifted Flat line column unit room bill residual)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "V" => Fin (dimension k) → ZMod (modulus k)

local notation "Replies" => Bits (dimension k) → Correction.Affine.Body k

open DigitSlice (Secure Noises Observers face)
open NativeDiagonal (energy_rank random_energy)

/-- All responses, a complete base matrix and the two indices are available
before the protocol starts. The private update of row i and the private
digit increments in column c overlap in exactly one cell. -/
def table (F : Fun) (i : Pos) (c : Col) (j : ℕ) (A : Mask) (y : Body)
    (z : Body) (x : Ks) :=
  F (A + maskAt k c ((2:R)^j • (binaryEmbed x : V)) + patch k i z,y)

def Interactive (F : Fun) (b : ℕ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), ∀ j : ℕ, d.val ≤ j → j < W →
    ∀ A y, NativeSparse.Random 1 b (table k F i (levelRow k (i,u) d) j A y)

def Rank (F : Fun) (b : ℕ) :=
  ∀ (i : Pos) (u : Fin (N+1)) (d : Level), ∀ j : ℕ, d.val ≤ j → j < W →
    ∀ A y (t : Replies),
      (Matrix.of (fun s ↦ table k F i (levelRow k (i,u) d) j A y (t s))).rank ≤ 2^b

theorem via_protocol (F : Fun) {b : ℕ} (h : Interactive k F b) :
    Fits k F b := by
  intro i u d j hd hj
  right
  intro y A t
  exact random_energy ((h i u d j hd hj A y).pull t id)

theorem via_rank (f : ViewObserver k) {b : ℕ} (h : Rank k (out k f) b) :
    Fits k (out k f) b := by
  intro i u d j hd hj
  right
  intro y A t
  have hr := Nat.cast_le (α := ℝ) |>.mpr (h i u d j hd hj A y t)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hr
  refine (energy_rank _ ?_).trans hr
  exact fun _ _ ↦ unit k f _

def Available (f : Observers) :=
  ∀ᶠ i in atTop, ∃ b, b + 2*i ≤ dimension i ∧ Fits i (out i (f i)) b

def Talks (f : Observers) :=
  ∀ᶠ i in atTop, ∃ b, b + 2*i ≤ dimension i ∧ Interactive i (out i (f i)) b

def Ranks (f : Observers) :=
  ∀ᶠ i in atTop, ∃ b, b + 2*i ≤ dimension i ∧ Rank i (out i (f i)) b

theorem family (χ : Noises) (f : Observers) (hf : Available f) : Secure χ f := by
  refine negligible_of_eventuallyLE ?_ DigitSlice.small
  filter_upwards [hf] with i hi
  obtain ⟨b,hb,h⟩ := hi
  exact ENNReal.ofReal_le_ofReal (bound i (χ i) _ hb h)

theorem interactive (χ : Noises) (f : Observers) (hf : Talks f) : Secure χ f := by
  apply family
  filter_upwards [hf] with i hi
  obtain ⟨b,hb,h⟩ := hi
  exact ⟨b,hb,via_protocol i _ h⟩

theorem rank (χ : Noises) (f : Observers) (hf : Ranks f) : Secure χ f := by
  apply family
  filter_upwards [hf] with i hi
  obtain ⟨b,hb,h⟩ := hi
  exact ⟨b,hb,via_rank i _ h⟩

theorem original (f : Observers) (hf : Talks f ∨ Ranks f) : Secure fresh f :=
  hf.elim (interactive fresh f) (rank fresh f)

end FormalProof4FHE.LWE.GSWOneCircular.DigitOwner
