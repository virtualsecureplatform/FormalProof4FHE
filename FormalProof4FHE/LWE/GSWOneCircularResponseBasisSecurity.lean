import FormalProof4FHE.LWE.GSWOneCircularResponseBasisPairs

/-! # Window summaries at reference positions in the existing key -/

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

/-! ## Security from mean bounds in the reference coordinates -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem decay (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i)))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (u i))) := by
  have h := scaled (size^2) (scaled 2 (scaled ((Polynomial.X+1)^2) hu))
  refine negligible_of_le ?_ h
  intro i
  rw [charge,cost,Polynomial.eval_pow,size_eq,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
  exact le_rfl

def Uses (j a u : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ e : Partition i (j i),
    Checks i (block i e) (a i) (u i) (PairBalance.test i (D i))

theorem security {j a : ℕ → ℕ} (h : Paid j a) (P : Polynomial ℕ)
    (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P) (hc : Uses j a u D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,hε,ht⟩ := LocalLevels.comparison h P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hε (decay u hu))
  filter_upwards [ht,hc,LocalLevels.active_bound] with i hi ho hk
  obtain ⟨e,he⟩ := ho
  let ι := ParityGrid.place (j i) (a i)
  have hh := (le_abs_self _).trans (hi e ι _ (hD i))
  exact ENNReal.ofReal_le_ofReal ((sub_le_iff_le_add.mp hh).trans
    (add_le_add le_rfl (estimate i e ι hk _ he)))

theorem combined (hl : Hard dimension) :
    Operational.Reusable IntervalCover.noise ∧ Operational.Through IntervalCover.noise 14 ∧
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Uses j a band D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := Operational.interval_family hl
  obtain ⟨j,a,hm,ht,h⟩ := LocalLevels.growing hl
  exact ⟨hc,hg,j,a,hm,ht,h,fun P ↦ security h.paid P band IntervalBits.decay⟩

end

/-! ## Window summaries only at the reference columns -/

section

variable (k : ℕ)
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Col" => Fin (count k)
local notation "W" => width k
local notation "out" => PairBalance.test k
local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "base" => (width k - IntervalBits.band k)

def perPair (P : Fun → Col → ℕ → Prop) (H : SetK) (depth : ℕ) (F : Fun) :=
  ∀ p : Pair k H, ∀ t, base+depth+1 ≤ t → t < W →
    P (pull k F (reference k p) (vector k p)) (reference k p) t

def Window (h : ℕ) (F : Fun) (c : Col) (t : ℕ) : Prop :=
  ∃ l g, l+g = t ∧ WindowMask.Encoded k F c l g h

def Typical (h : ℕ) (F : Fun) (c : Col) (t : ℕ) : Prop :=
  ∃ l g, l+g = t ∧ WindowMask.failure k F c l g (h+1) ≤ (1/2:ℝ)^(h+1)

def Suffices (h : ℕ) (P : Fun → Col → ℕ → Prop) :=
  ∀ F, (∀ X, |F X| ≤ 1) → ∀ c t, t < W → P F c t → SmallMean k F c t h

theorem window (h : ℕ) : Suffices k h (Window k h) := by
  rintro F hu c _ ht ⟨l,g,rfl,he⟩
  exact WindowMask.exact_mean k hu ht he

theorem typical (h : ℕ) : Suffices k h (Typical k h) := by
  rintro F hu c _ ht ⟨l,g,rfl,he⟩
  exact WindowMask.usual_mean k hu ht he

theorem alternative {h : ℕ} {P Q : Fun → Col → ℕ → Prop}
    (hp : Suffices k h P) (hq : Suffices k h Q) :
    Suffices k h (fun F c t ↦ P F c t ∨ Q F c t) := by
  intro F hu c t ht he
  exact he.elim (hp F hu c t ht) (hq F hu c t ht)

theorem checks {H : SetK} {depth h : ℕ} {D : O} {P : Fun → Col → ℕ → Prop}
    (hp : Suffices k h P) (he : perPair k P H depth (out D)) :
    Checks k H depth h (out D) :=
  fun p t hl ht ↦ hp _ (unit k (DigitSlice.unit k D) _ _) _ t ht (he p t hl ht)

end
section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k) d

theorem family {j a : ℕ → ℕ} (h : Paid j a)
    {Q : ∀ i, (HelperEntropy.Observation i → ℝ) → Fin (count i) → ℕ → Prop}
    (hq : ∀ i, Suffices i (band i) (Q i)) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ e : Partition i (j i),
      perPair i (Q i) (block i e) (a i) (PairBalance.test i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply security h P band IntervalBits.decay D hD
  filter_upwards [hc] with i hi
  obtain ⟨e,he⟩ := hi
  exact ⟨e,checks i (hq i) he⟩

theorem summary (hl : Hard dimension) :
    ∃ j a : ℕ → ℕ, Monotone a ∧ Tendsto a atTop atTop ∧ Valid j a ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        (∀ᶠ i in atTop, ∃ e : Partition i (j i), perPair i (Window i (band i))
          (block i e) (a i) (PairBalance.test i (D i))) →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨j,a,hm,ht,h⟩ := LocalLevels.growing hl
  exact ⟨j,a,hm,ht,h,family h.paid (fun i ↦ window i (band i))⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseBasis
