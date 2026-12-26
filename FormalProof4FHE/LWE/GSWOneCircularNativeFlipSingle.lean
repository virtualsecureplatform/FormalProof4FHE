import FormalProof4FHE.LWE.GSWOneCircularNativeFlipReference

/-! # Circular security and a single hidden control complement -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open Tangent.Clique.Direct
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw)
open Tangent.Clique.Direct.Complement.Single (gradient value)
open Interaction (Groups)
open Extrapolate (score delta)

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWQuadraticPreimageGSW
local notation "W" => width k
local notation "O" => StoredParity.Circuit.View k
local notation "loadView" => unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "GroupN" => Finset (Fin (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open NativeSpan (flipAt capacity flipsGap flipCount)
attribute [local instance] dim_ne
local notation "oneView" => Complement.Single.one (n := N) (fresh k) g pub

/-- One fresh stored key in both branches. In the second branch a uniform hidden
index selects the control to subtract from the gadget. -/
noncomputable def gap (d : offer) : ℝ := |Extrapolate.delta realView oneView d|

def Hidden : Prop :=
  ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (d i)))

theorem gap_eq_gradient (d : offer) (T : GroupN) :
    gap k (applyTo g pub d T) = |gradient (value (fresh k) g pub d) T| := by
  rw [gap,Complement.Single.single_gap]

/-- The polynomial loss charges a path on the cube, without computing a
randomized subset sampler in the distinguishing circuit. -/
theorem select (d : offer) :
    ∃ A : GroupN, ∀ T : GroupN,
      |score realView d - value (fresh k) g pub d T| ≤
        (T.card:ℝ) * ((N:ℝ) * gap k (applyTo g pub d A)) := by
  let F := value (fresh k) g pub d
  obtain ⟨A,_,hA⟩ := Finset.exists_max_image Finset.univ (fun T ↦ |gradient F T|)
    Finset.univ_nonempty
  refine ⟨A,fun T ↦ ?_⟩
  rw [gap_eq_gradient,← Complement.Single.origin]
  exact path_bound F (fun U ↦ hA U (Finset.mem_univ _)) T

theorem circular_of_hidden (hl : Hard dimension) (h : Hidden) : Circular := by
  intro P d hd
  choose A hA using fun i ↦ select i (d i)
  let D := fun i ↦ applyTo (native i) (publicSamples i) (d i) (A i)
  have hs : Small D (cost P) := fun i ↦ public_gates i P (d i) (hd i) (A i)
  have hm := negligible_polynomial_mul (h (cost P) D hs) (size^2)
  have he := negligible_ofReal_add retry_small (NativeSpan.flips_secure hl P d hd)
  refine negligible_of_eventuallyLE ?_ (negligible_add hm he)
  filter_upwards [NativeSpan.enough_flips] with i hi
  obtain ⟨T,_,ht⟩ := short_complement i (d i) hi
  have hn : T.card ≤ dimension i := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
  rw [Pi.add_apply,Polynomial.eval_pow,size_eq,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul
    (Nat.cast_nonneg _),Nat.cast_pow]
  refine le_trans ?_ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add ((hA i T).trans ?_) ht)
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

theorem gap_le (d : offer) :
    ∃ T : GroupN, gap k d ≤
      |score realView d - score uniformView d| +
      |score realView (applyTo g pub d T) - score uniformView (applyTo g pub d T)| := by
  let F := value (fresh k) g pub d
  let p := score uniformView d
  obtain ⟨A,_,ha⟩ := Finset.exists_max_image Finset.univ (fun T ↦ |F T - p|) Finset.univ_nonempty
  refine ⟨A,?_⟩
  have he : score oneView d = 𝔼 i, F {i} := by
    unfold Extrapolate.score Complement.Single.one
    simp only [bind_assoc,LawfulMonad.pure_bind]
    rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
      Fintype.expect_eq_sum_div_card]
    rfl
  rw [gap,Extrapolate.delta,he,ideal_apply]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (s := Finset.univ (α := Fin N))
    Finset.univ_nonempty (score uniformView d)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ ha {i} (Finset.mem_univ _))

theorem real_to_ideal (hl : Hard dimension) (hc : Circular) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal |score (real (native i) (dimension i)
      (publicSamples i) (fresh i)) (d i) - score (GSWOneCircular.ideal (native i)
        (dimension i) (publicSamples i)) (d i)|) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P d hd) (zero_to_ideal hl P d hd))
  exact fun _ ↦ ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

theorem hidden_of_circular (hl : Hard dimension) (hc : Circular) : Hidden := by
  intro P d hd
  choose T hT using fun i ↦ gap_le i (d i)
  let D := fun i ↦ applyTo (native i) (publicSamples i) (d i) (T i)
  have hs : Small D (cost P) := fun i ↦ public_gates i P (d i) (hd i) (T i)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hT i))
    (negligible_ofReal_add (real_to_ideal hl hc P d hd) (real_to_ideal hl hc _ D hs))

theorem circular_iff_hidden (hl : Hard dimension) : Circular ↔ Hidden :=
  ⟨hidden_of_circular hl,circular_of_hidden hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeFlip
