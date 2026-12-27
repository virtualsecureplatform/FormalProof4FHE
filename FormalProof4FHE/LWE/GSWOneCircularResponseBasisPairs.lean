import FormalProof4FHE.LWE.GSWOneCircularResponseBasisCoordinates

/-! # Expansion in one public direction per unordered pair -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseBasis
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
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover (noise)
open Restriction (join masks Masks joined)
open IntervalLift (first second toll fee)
open LocalInterval (Partition block expand AffineOn Priced)
open ParityGrid (Place Layout encode model turn belongs)
open NativeParity (offset)
open IntervalDepth (observe)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open LocalLevels (Active Internal Affected delta proxy change gap Paid Valid)
open IntervalBits (mass frame bitAt)
open DigitSlice (coefficient bill)
open WindowMask (SmallMean)

/-! ## A public direction for each unordered pair in the block -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "W" => width k
local notation "z" => (2 : ZMod (modulus k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => (width k - IntervalBits.band k)

abbrev Pair (H : SetK) := {p : Pos × Pos // p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 < p.2}

theorem pair_count (H : SetK) : Fintype.card (Pair k H) ≤ N^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using
    Fintype.card_le_of_injective (fun p : Pair k H ↦ p.val) Subtype.val_injective

def firstLevel : Level := ⟨base,by
  change W-band k < W
  exact Nat.sub_lt (by unfold width scale; positivity) (by unfold band; positivity)⟩

variable {H : Finset (Fin (dimension k))}

def reference (p : Pair k H) : Col := atPair p.val.1 p.val.2 (firstLevel k)

noncomputable def vector (p : Pair k H) : Y := fun c ↦
  if Internal k H c then
    match address k c with
    | some (i,u,d) => if (min i u,max i u) = p.val then z^(d.val-base) else 0
    | none => 0
  else 0

theorem entry (p : Pair k H) {i u : Pos} {d : Level} (h : Active k H i u d) :
    vector k p (atPair i u d) =
      if (min i u,max i u) = p.val then z^(d.val-base) else 0 := by
  have hc : Internal k H (atPair i u d) := ⟨i,u,d,h,rfl⟩
  erw [vector,ite_eq_left hc,address_pair]

theorem active_first (p : Pair k H) :
    Active k H p.val.1 p.val.2 (firstLevel k) :=
  ⟨p.property.1,p.property.2.1,p.property.2.2.ne,le_rfl⟩

theorem own (p : Pair k H) : vector k p (reference k p) = 1 := by
  rw [reference,entry k p (active_first k p),min_eq_left p.property.2.2.le,
    max_eq_right p.property.2.2.le,ite_eq_left (Prod.eta _)]
  simp [firstLevel]

def sort {i u : Pos} {d : Level} (h : Active k H i u d) : Pair k H :=
  ⟨(min i u,max i u),by
    obtain ⟨hi,hu,hne,_⟩ := h
    rcases lt_or_gt_of_ne hne with he|he
    · simpa only [min_eq_left he.le,max_eq_right he.le] using And.intro hi (And.intro hu he)
    simpa only [min_eq_right he.le,max_eq_left he.le] using And.intro hu (And.intro hi he)⟩

end

/-! ## The GSW correction lies in the span with a common power of two -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)

local notation "Pos" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "z" => (2 : ZMod (modulus k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => (width k - IntervalBits.band k)
variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e

theorem from_reference (hk : cutoff k ≤ base) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) :
    delta k e ι l s (atPair i u d) =
      z^(d.val-base) * delta k e ι l s (reference k (sort k h)) := by
  have h₀ : Active k T i u (firstLevel k) :=
    ⟨h.1,h.2.1,h.2.2.1,le_rfl⟩
  rw [LocalLevels.relative k e ι hk l s h h₀ h.2.2.2]
  rcases lt_or_gt_of_ne h.2.2.1 with hu|hu
  · simp only [reference,sort,min_eq_left hu.le,max_eq_right hu.le]
    rfl
  simp only [reference,sort,min_eq_right hu.le,max_eq_left hu.le]
  rw [LocalLevels.symmetric k e ι hk l s h₀]
  rfl

theorem decompose (hk : cutoff k ≤ base) (l s : Ks) :
    ∃ b : Pair k T → RingK,
      delta k e ι l s = ∑ p, (z^(base+a+1) * b p) • vector k p := by
  choose b hb using fun p : Pair k T ↦ LocalLevels.factor k e ι hk l s (active_first k p)
  refine ⟨b,?_⟩
  funext c
  rw [Finset.sum_apply]
  by_cases hc : Internal k T c
  · obtain ⟨i,u,d,h,rfl⟩ := hc
    rw [Finset.sum_eq_single (sort k h)]
    · have h₁ : delta k e ι l s (reference k (sort k h)) =
          z^(base+a+1) * b (sort k h) := hb _
      erw [Pi.smul_apply,smul_eq_mul,entry k _ h,ite_eq_left (show
        (min i u,max i u) = (sort k h).val from rfl),from_reference k e ι hk l s h,h₁,mul_comm]
    · intro p _ hp
      have hn : (min i u,max i u) ≠ p.val := fun he ↦ hp (Subtype.ext he.symm)
      erw [Pi.smul_apply,entry k p h,ite_eq_right hn,smul_zero]
    simp
  simp [LocalLevels.outside k e ι l s hc,vector,hc]

end

/-! ## A uniform estimate using a single column for each unordered pair -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

local notation "out" => PairBalance.test k
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "base" => (width k - IntervalBits.band k)
variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e
local notation "E" => LocalInterval.expand k e ι

def Checks (H : SetK) (depth h : ℕ) (F : Fun) :=
  ∀ p : Pair k H,
    Controlled k F (reference k p) (vector k p) (base+depth+1) h

noncomputable def charge (h : ℕ) := ((N^2:ℕ):ℝ) * cost k h

theorem estimate (hk : cutoff k ≤ base) {h : ℕ} (D : O)
    (hm : Checks k T a h (out D)) :
    gap k e ι D ≤ charge k h := by
  obtain ⟨u,hu,hu'⟩ := span k D (reference k (H := T)) (vector k) (own k) hm
  have hb (l s : Ks) : |change k e ι D l s| ≤ u s := by
    obtain ⟨b,hb⟩ := decompose k e ι hk l s
    rw [change,hb]
    exact (hu' s).2 _ b
  have he : gap k e ι D ≤ 𝔼 s, u s := by
    rw [gap,ParityGrid.uniform k E u]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun l _ ↦ ?_)
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ hb l (encode E l x))
  exact he.trans (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pair_count k T))
    (by unfold cost; positivity)))

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseBasis
