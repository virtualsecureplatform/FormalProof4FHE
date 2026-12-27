import FormalProof4FHE.LWE.GSWOneCircularLocalIntervalPlacement

/-! # The remaining changes to the products inside a local parity table -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalLevels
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

/-! ## Using the parity correction only inside the small block -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "SetK" => Finset (Fin (dimension k))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "W" => width k
local notation "outer" => NativeInterior.outside k

def Active (H : SetK) (i j : Pos) (d : Level) : Prop :=
  i ∈ H ∧ j ∈ H ∧ i ≠ j ∧ W-band k ≤ d.val

def Internal (H : SetK) (c : Col) :=
  ∃ i j d, Active k H i j d ∧ c = levelRow k (i,j.succ) d

def Affected (H : SetK) (a : ℕ) (c : Col) (t : ℕ) :=
  ∃ i j d, Active k H i j d ∧ c = levelRow k (i,j.succ) d ∧ d.val+a+1 ≤ t

theorem absent (H : SetK) (s : Ks) (c : Col) (hc : ¬ Internal k H c) :
    high k H (band k) s c = 0 := by
  revert hc
  refine NativePad.columns k (P := fun c ↦ ¬ Internal k H c → high k H (band k) s c = 0)
    ?_ ?_ c
  · intro i _
    simp [IntervalBits.high,address_public]
  intro i j d he
  cases j using Fin.cases with
  | zero => simp [IntervalBits.high,address_body]
  | succ j =>
    simp only [IntervalBits.high,address_pair]
    refine ite_eq_right ?_
    intro h
    exact he ⟨i,j,d,⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2⟩,rfl⟩

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

local notation "Col" => Fin (count k)
local notation "outer" => NativeInterior.outside k

variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e
local notation "E" => LocalInterval.expand k e ι

noncomputable def partialSignal (l s : Ks) : Y := fun c ↦
  if Internal k T c then ParityGrid.corrected k E l s c else 0

noncomputable def proxy (l s : Ks) := offset s (outer (fun _ ↦ T) s) + partialSignal k e ι l s

noncomputable def delta (l s : Ks) := high k T (band k) s - partialSignal k e ι l s

theorem affine (hk : 2 ≤ k) : AffineOn k e ι (proxy k e ι) := by
  intro l
  have hc (c : Col) :
      NativeXor.Fits (belongs E l) (fun s ↦ partialSignal k e ι l s c) := by
    by_cases hi : Internal k T c
    · simp only [partialSignal,ite_eq_left hi]
      exact ParityGrid.coefficients k E hk l c
    simp only [partialSignal,ite_eq_right hi]
    exact NativeXor.constant _
  choose u v hv using hc
  let B : Mask := Matrix.of (fun i c ↦ u c i)
  let R := outer (fun _ ↦ T) l
  refine ⟨-R.1 + B,R.2 + v,?_⟩
  intro s hs
  have hp : partialSignal k e ι l s = binaryEmbed s ᵥ* B + v := by
    ext c
    exact hv c s hs
  have ho : outer (fun _ ↦ T) s = R := by
    unfold NativeInterior.outside
    rw [LocalInterval.fixed_record k e ι l s hs]
    rfl
  rw [proxy,ho,offset,hp,vecMul_add,vecMul_neg]
  abel

theorem phases (l s : Ks) :
    sig s = proxy k e ι l s + delta k e ι l s + low k T (band k) s := by
  rw [← NativePatch.stamp_offset,IntervalBits.phases k T (band k),proxy,delta]
  abel

theorem outside (l s : Ks) {c : Col} (hc : ¬ Internal k T c) :
    delta k e ι l s c = 0 := by
  simp only [delta,Pi.sub_apply,partialSignal,ite_eq_right hc,absent k _ s c hc,sub_zero]

end

/-! ## The exact shift of every affected response -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "RingK" => ZMod (modulus k)

local notation "Pos" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "W" => width k
local notation "z" => (2 : ZMod (modulus k))

variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e
local notation "E" => LocalInterval.expand k e ι

theorem active_bound : ∀ᶠ k in atTop, cutoff k ≤ width k - band k := by
  filter_upwards [IntervalBits.band_small 1] with i hi
  rw [pow_one] at hi
  unfold cutoff width scale
  omega

theorem inside (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) :
    delta k e ι l s (levelRow k (i,u.succ) d) =
      -(z^d.val) * (2 * turn k E l s i u) := by
  have hc : Internal k T (levelRow k (i,u.succ) d) := ⟨i,u,d,h,rfl⟩
  obtain ⟨hi,hu,hne,hd⟩ := h
  erw [delta,Pi.sub_apply,partialSignal,ite_eq_left hc,ParityGrid.corrected_pair k E l s i u d hne,
    ite_eq_left (hk.trans hd)]
  cases hx : s i <;> cases hy : s u <;>
    simp [IntervalBits.high,address_pair,IntervalBits.Live,hx,hy,hd,hi,hu,hne,NativeXor.val]; ring

theorem symmetric (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) :
    delta k e ι l s (levelRow k (i,u.succ) d) =
      delta k e ι l s (levelRow k (u,i.succ) d) := by
  have h' : Active k T u i d := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2⟩
  rw [inside k e ι hk l s h,inside k e ι hk l s h',ParityGrid.turn_symm k E l s i u]

theorem factor (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) :
    ∃ v : RingK, delta k e ι l s (levelRow k (i,u.succ) d) = z^(d.val+a+1) * v := by
  rw [inside k e ι hk l s h]
  unfold turn
  refine ⟨-((ParityGrid.symmetric (R := RingK) E l).choose s i u),?_⟩
  rw [pow_succ,pow_add]
  ring

theorem low_bits (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) (x : RingK) :
    (x + delta k e ι l s (levelRow k (i,u.succ) d)).val % 2^(d.val+a+1) =
      x.val % 2^(d.val+a+1) := by
  rw [inside k e ι hk l s h]
  exact ParityGrid.low k d x _

theorem relative (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d d₀ : Level}
    (h : Active k T i u d) (h₀ : Active k T i u d₀) (hd : d₀.val ≤ d.val) :
    delta k e ι l s (levelRow k (i,u.succ) d) =
      z^(d.val-d₀.val) * delta k e ι l s (levelRow k (i,u.succ) d₀) := by
  rw [inside k e ι hk l s h,inside k e ι hk l s h₀,
    ← mul_assoc (z^(d.val-d₀.val)),mul_neg,
    ← pow_add,Nat.sub_add_cancel hd]

theorem top (hk : cutoff k ≤ W-band k) (l s : Ks) {i u : Pos} {d : Level}
    (h : Active k T i u d) (hd : W ≤ d.val+a+1) :
    delta k e ι l s (levelRow k (i,u.succ) d) = 0 := by
  obtain ⟨v,hv⟩ := factor k e ι hk l s h
  rw [hv,← Nat.add_sub_of_le hd,pow_add]
  have hz : z^W = 0 := by
    rw [show z = ↑(2:ℕ) by simp,← Nat.cast_pow,
      show 2^W = modulus k by unfold modulus; rfl,ZMod.natCast_self]
  rw [hz,zero_mul,zero_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalLevels
