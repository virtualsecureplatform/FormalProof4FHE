import FormalProof4FHE.LWE.GSWOneCircularLocalLevelsProducts

/-! # Reduction to a signed comparison preserving relative responses -/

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

/-! ## Comparison with the affine signal on a block of the original key -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e
local notation "E" => LocalInterval.expand k e ι

local notation "pen" => IntervalBits.loss k (IntervalBits.band k)

noncomputable def change (f : O) (l s : Ks) :=
  adj f s (proxy k e ι l s + delta k e ι l s) - adj f s (proxy k e ι l s)

noncomputable def gap (f : O) := |𝔼 l, 𝔼 x, change k e ι f l (encode E l x)|

noncomputable def error (f : O) :=
  𝔼 l, 𝔼 x, |adj f (encode E l x) (proxy k e ι l (encode E l x)) - adj f (encode E l x) 0|

theorem point (f : O) (l s : Ks) :
    |adj f s (sig s) - adj f s 0 - change k e ι f l s| ≤
      pen + |adj f s (proxy k e ι l s) - adj f s 0| := by
  rw [change,phases k e ι l s,
    show ∀ a b c d : ℝ, a - b - (c - d) = a - c + (d - b) from fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add (IntervalBits.erase k T (band k) f s _) le_rfl)

theorem bound (f : O) : |adv f - gap k e ι f| ≤ pen + error k e ι f := by
  rw [IntervalGrid.advantage_eq,gap,error,ParityGrid.uniform k E]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty pen]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs =>
    lhs
    rw [← Finset.expect_const (ι := Bits (ParityGrid.free j (a+2))) Finset.univ_nonempty pen]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ point k e ι f l (encode E l x)

theorem finite (hk : 2 ≤ k) {P : Polynomial ℕ} {ε : ℝ} (hp : Priced k j a P ε)
    (f : O) (hf : Mixture wire f (P.eval k)) :
    |adv f - gap k e ι f| ≤ pen + ε :=
  (bound k e ι f).trans (add_le_add le_rfl (hp e ι _ (affine k e ι hk) f hf))

end

/-! ## Relative responses and unmodified digits outside the remaining change -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

local notation "W" => width k
local notation "z" => (2 : ZMod (modulus k))

variable {a j : ℕ} (e : LocalInterval.Partition k j) (ι : ParityGrid.Place j a)
local notation "T" => LocalInterval.block k e

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d

/-- In a high internal pair, keep the low digits and all differences
which cancel the common scaled correction. -/
def Agrees (H : SetK) (a : ℕ) (b c : Y) : Prop :=
  (∀ j, ¬ Internal k H j → b j = c j) ∧
  ∀ i u d, Active k H i u d →
    (b (atPair i u d)).val % 2^(d.val+a+1) = (c (atPair i u d)).val % 2^(d.val+a+1) ∧
    b (atPair i u d) - b (atPair u i d) = c (atPair i u d) - c (atPair u i d) ∧
    ∀ d₀, Active k H i u d₀ → d₀.val ≤ d.val →
      b (atPair i u d) - z^(d.val-d₀.val)*b (atPair i u d₀) =
        c (atPair i u d) - z^(d.val-d₀.val)*c (atPair i u d₀)

def Reads (H : SetK) (a : ℕ) (f : O) :=
  ∀ (A : Mask) (b c : Y), Agrees k H a b c → f (save (A,b)) = f (save (A,c))

theorem agrees (hk : cutoff k ≤ W-band k) (l s : Ks) (b : Y) :
    Agrees k T a (b + delta k e ι l s) b := by
  constructor
  · intro c hc
    rw [Pi.add_apply,outside _ _ _ _ _ hc,add_zero]
  intro i u d h
  refine ⟨low_bits k e ι hk l s h _,?_,?_⟩
  · erw [Pi.add_apply,Pi.add_apply]
    erw [symmetric k e ι hk l s h]
    abel
  intro d₀ h₀ hd
  erw [Pi.add_apply,Pi.add_apply]
  erw [relative k e ι hk l s h h₀ hd,mul_add]
  abel

theorem invariant (hk : cutoff k ≤ W-band k) (f : O) (hf : Reads k T a f)
    (l s : Ks) (v : Y) : adj f s (v + delta k e ι l s) = adj f s v := by
  rw [IntervalGrid.formula,IntervalGrid.formula]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [IntervalGrid.trial,IntervalGrid.trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext y
  rw [← add_assoc,add_right_comm _ (delta k e ι l s)]
  rw [hf A _ _ (agrees k e ι hk l s _)]

theorem vanish (hk : cutoff k ≤ W-band k) (f : O) (hf : Reads k T a f) :
    gap k e ι f = 0 := by simp [gap,change,invariant k e ι hk f hf]

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalLevels
