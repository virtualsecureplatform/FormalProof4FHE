import FormalProof4FHE.LWE.GSWOneCircularCyclicIntervalsEnvelope

/-! # Two shifted calls to the original stored-view test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticThreshold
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
open QuadraticSpace (embed square cross freshAt average)
open ResponseEnergy (rate)
open CyclicIntervals (highBit bit curve endpoints)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open QuadraticMeasurements (Smooth)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Item" => StoredParity.Circuit.View k
local notation "Tester" => StoredParity.Circuit.View k → Bool
local notation "unpack" => fun (X : StoredParity.Circuit.View k) ↦
  readView (native k) (maskingView (native k) X)

/-- The phase advances on a fixed response move. Other labels are invariant under both actions. -/
structure Form (d : Tester) where
  move : R → (Body)
  meter : Mask → (Body) →+ R
  phase : Mask → (Body) → R
  label : Mask → (Body) → Bool → Bool
  reads : ∀ A y, d (save (A,y)) = label A y (highBit (phase A y))
  advance : ∀ A y t, phase A (y+move t) = phase A y + t
  stable : ∀ A y t, label A (y+move t) = label A y
  linked : ∀ A y w, phase A (y+embed k w) = phase A y + meter A (embed k w)
  invariant : ∀ A y w, label A (y+embed k w) = label A y

def probe (d : Tester) (z : Body) : Tester :=
  NativeHints.read k d (0,z) ∘ unpack

theorem gate (d : Tester) (z : Body) (P : Polynomial ℕ) (hd : Builds S {d} (P.eval k)) :
    Builds S {probe k d z} ((queryPoly P).eval k) := by
  have h := (NativeHints.read_gates k P d hd (0,z)).subst unpack
  rw [show pull unpack {NativeHints.read k d (0,z)} = {probe k d z} from Set.image_singleton] at h
  exact h

theorem probe_value (d : Tester) (z : Body) (A : Mask) (y : Body) :
    probe k d z (save (A,y)) = d (save (A,y+z)) := by
  simp only [probe,Function.comp_apply,NativeHints.read,readView_storeTranscript,Prod.mk_add_mk,
    add_zero]

variable {d : StoredParity.Circuit.View k → Bool}

def fixed (h : Form k d) (up : Bool) (m : ℕ) (t : Fin (m+1)) (X : Item) :=
  CyclicIntervals.join up (probe k d (h.move ((t.val:R)-(m:R))) X)
    (probe k d (h.move (t.val:R)) X)

def observer (h : Form k d) (up : Bool) (m : ℕ) (X : Item) : ProbComp Bool := do
  let t ← $ᵗ Fin (m+1)
  return fixed k h up m t X

noncomputable def budget (P : Polynomial ℕ) := queryPoly P + queryPoly P + 1

theorem compiled (h : Form k d) (up : Bool) (m : ℕ) (P : Polynomial ℕ)
    (hd : Builds S {d} (P.eval k)) :
    Mixture S (observer k h up m) ((budget P).eval k) := by
  rw [budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact of_coins ($ᵗ Fin (m+1)) (fixed k h up m) fun t ↦
    combine (gate k d (h.move ((t.val:R)-(m:R))) P hd) (gate k d (h.move (t.val:R)) P hd)
      (CyclicIntervals.join up)

theorem at_input (h : Form k d) (up : Bool) (m : ℕ) (t : Fin (m+1)) (A : Mask) (y : Body) :
    fixed k h up m t (save (A,y)) =
      endpoints up m (h.label A y) (h.phase A y + (t.val:R)) := by
  simp only [fixed,probe_value,h.reads,h.advance,h.stable,← add_sub_assoc,endpoints]

theorem rate_eq (h : Form k d) (up : Bool) (m : ℕ) (A : Mask) (y : Body) :
    rate k (observer k h up m) A y = curve up m (h.label A y) (h.phase A y) := by
  simp only [ResponseEnergy.rate,observer,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,at_input,curve,CyclicIntervals.slide]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  cases endpoints up m (h.label A y) (h.phase A y + (t.val:R)) <;> simp [CyclicIntervals.bit]

theorem even : modulus k = 2*(modulus k/2) := by
  have hp : 0 < W := by unfold width scale; positivity
  have hq : modulus k = 2^W := by unfold modulus; rfl
  rw [hq]
  exact (Nat.mul_div_cancel' (dvd_pow_self 2 hp.ne')).symm

theorem smooth (h : Form k d) (up : Bool) (m L : ℕ) (hm : modulus k ≤ (m+1)*L) :
    Smooth k (observer k h up m) 1 L := by
  intro A
  refine ⟨fun _ ↦ h.meter A, fun y w v a ha hh ↦ ?_⟩
  rw [rate_eq,rate_eq,h.invariant,h.invariant]
  refine (CyclicIntervals.curve_smooth _ _ _ _ _).trans ?_
  have ht := (hh 0).trans hm
  rw [h.linked,h.linked,add_sub_add_left_eq_sub]
  rw [map_add,map_add,add_sub_add_left_eq_sub] at ht
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm (L:ℝ)]
  exact_mod_cast ht

theorem gap_at (h : Form k d) (m : ℕ) (hm : m ≤ modulus k/2) (A : Mask) :
    (𝔼 y, (rate k (observer k h true m) A y - rate k (observer k h false m) A y)) ≤
      2*(m:ℝ)/modulus k := by
  let f (y : Body) := rate k (observer k h true m) A y - rate k (observer k h false m) A y
  have he : (𝔼 y, f y) = 𝔼 y, 𝔼 t, f (y+h.move t) := by
    conv_rhs => rw [Finset.expect_comm]
    conv_lhs => rw [← Fintype.expect_const (ι := R) (𝔼 y, f y)]
    refine Finset.expect_congr rfl fun t _ ↦ ?_
    exact (Fintype.expect_equiv (Equiv.addRight (h.move t)) _ _ fun _ ↦ rfl).symm
  rw [he]
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  simp only [f,rate_eq,h.advance,h.stable]
  refine le_trans (le_of_eq ?_) (CyclicIntervals.gap (even k) hm (h.label A y))
  exact Fintype.expect_equiv (Equiv.addLeft (h.phase A y)) _ _ fun _ ↦ rfl

theorem gap (h : Form k d) (m : ℕ) (hm : m ≤ modulus k/2) :
    score idealView (observer k h true m) - score idealView (observer k h false m) ≤
      2*(m:ℝ)/modulus k := by
  simp only [ResponseEnergy.ideal,ResponseEnergy.baseline,← Finset.expect_sub_distrib]
  exact Finset.expect_le Finset.univ_nonempty (fun A _ ↦ gap_at k h m hm A)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticThreshold
