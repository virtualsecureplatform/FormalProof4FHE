import FormalProof4FHE.LWE.GSWOneCircularLinearSwapReduction

/-! # Full linear-size circular security and one public LWE response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LinearPublic
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ConcreteBudget (keyBits)
open StoredParity.Circuit.Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack budget)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (input)
open NativeShift (shifted)
open NativeHold (shift_twice)
open NativePad (encode freshAt fresh_eq)
open Extrapolate (score)
open LinearSwap (diff delta route)
open Finset
open NativePad (avg_prod)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Body" => (Fin (count k) → ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "target" => stamp (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "iid" => ProbComp.sampleIID (count k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Addr" => Fin (count k)
local notation "fr" => StoredParity.Circuit.Correction.Affine.Digits.Swap.first k

/-! ## Uniformly translating all responses gives the ideal distribution -/

theorem erase (s : Ks) (e : Body) (F : Obs → ℝ) :
    (𝔼 A, 𝔼 y : Body, F (encode k s A e + target s + (0,y))) = 𝔼 X, F X := by
  rw [avg_prod F]
  refine Fintype.expect_equiv (Equiv.addRight (target s).1) _ _ fun A ↦ ?_
  let v := (encode k s A e + target s).2
  refine Fintype.expect_equiv (Equiv.addLeft v) _ _ fun y ↦ ?_
  exact congrArg F (Prod.ext (add_zero _) rfl)

theorem randomize (d : offer) (s : Ks) :
    (𝔼 y : Body, observe k (shifted k d (0,y)) s s) = score idealView d := by
  let F (X : Obs) := Pr[= true | d (save X)].toReal
  have hu : score idealView d = 𝔼 X : Obs, F X := by
    simp only [score,GSWOneCircular.ideal,PartialSearch.event,expectation_map,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    rfl
  rw [hu,← expectation_const (iid) (𝔼 X : Obs, F X)]
  simp only [fresh_eq,freshAt,PartialSearch.event,shifted,unpack,readView_storeTranscript]
  simp only [← HelperEntropy.exchange (iid)]
  refine congrArg (expectation (iid)) (funext fun e ↦ ?_)
  rw [expect_comm]
  exact erase k s e F

theorem endpoint (d : offer) :
    (𝔼 y : Body, score realView (shifted k d (0,y))) = score idealView d := by
  simp only [NativeUnit.real_score]
  rw [expect_comm]
  simp only [randomize,expect_const univ_nonempty]

/-! ## A single test for all steps in the response hybrid -/

theorem single (d : offer) (j : Addr) (a : R) (w : Obs) :
    ∃ z : Obs, |diff k (shifted k d w) j a| ≤ 4 * PublicLWE.gap k (route k d j z) := by
  obtain ⟨z,hz⟩ := LinearSwap.comparison k (shifted k d w) j a
  unfold route at hz
  rw [shift_twice] at hz
  exact ⟨_,hz⟩

theorem chosen (d : offer) :
    ∃ (j : Addr) (z : Obs), ∀ (i : Addr) (a : R) (w : Obs),
      |diff k (shifted k d w) i a| ≤ 4 * PublicLWE.gap k (route k d j z) := by
  let _ : Nonempty (Addr) := ⟨fr⟩
  obtain ⟨⟨j,z⟩,_,h⟩ := exists_max_image univ
    (fun p : (Addr) × Obs ↦ 4 * PublicLWE.gap k (route k d p.1 p.2)) univ_nonempty
  refine ⟨j,z,fun i a w ↦ ?_⟩
  obtain ⟨t,ht⟩ := single k d i a w
  exact ht.trans (h (i,t) (mem_univ _))

/-- All earlier changes are hardwired into the same translation,
so the circuit cost does not accumulate along the hybrid. -/
theorem path (d : offer) {ε : ℝ}
    (h : ∀ (i : Addr) (a : R) (w : Obs), |diff k (shifted k d w) i a| ≤ ε)
    (y : Body) (T : Finset (Addr)) :
    |score realView (shifted k d (∑ i ∈ T, delta k i (y i))) - score realView d| ≤
      T.card * ε := by
  induction T using Finset.induction_on with
  | empty => simp [LinearSwap.shift_zero]
  | @insert j T hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm (_ * ε) ε]
    have he := h j (y j) (∑ i ∈ T, delta k i (y i))
    rw [LinearSwap.diff,shift_twice] at he
    exact (abs_sub_le _ _ _).trans (add_le_add he ih)

theorem total (y : Body) : (∑ i, delta k i (y i)) = (0,y) := by
  apply Prod.ext
  · simp [delta,Prod.fst_sum]
  funext j
  simp [delta,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]

/-- No computational assumption is used in this direction. All
columns, including every same-key public row, are present. -/
theorem reduction (d : offer) {b : ℕ} (hd : Mixture S d b) :
    ∃ D : offer, Mixture S D (2*keyBits k+b) ∧
      |score realView d - score idealView d| ≤ 4*(M:ℝ) * PublicLWE.gap k D := by
  obtain ⟨j,z,h⟩ := chosen k d
  refine ⟨_,LinearSwap.route_gates k d j z hd,?_⟩
  rw [abs_sub_comm,← endpoint,← expect_const (ι := Body) univ_nonempty (score realView d),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun y _ ↦ ?_)
  have ht := path k d h y univ
  rw [total,card_univ,Fintype.card_fin] at ht
  exact ht.trans_eq (by ring)

/-! ## Equivalence at linear gate count with no hardness premise -/

open KeyLinear (Linear Protected linear_iff enough envelope truncate)
open DigitSlice (Observers)

def Uniform : Prop := ∀ F : Observers, Linear F →
  negligible (fun k ↦ ENNReal.ofReal (uniformGap F k))

/-- A single ordinary response, with the other public samples and
all the original controls still present. -/
def Auxiliary : Prop := ∀ F : Observers, Linear F →
  negligible (fun k ↦ ENNReal.ofReal (PublicLWE.gap k (F k)))

theorem cost (k : ℕ) : 4 * count k ≤ (envelope 4).eval k := by
  have hw : 0 < width k := by unfold width scale; positivity
  refine le_trans (Nat.mul_le_mul_left 4 ?_) (enough k 4)
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (dimension k)))
    (Nat.le_mul_of_pos_right _ hw)

theorem of_auxiliary (h : Auxiliary) : Uniform := by
  intro F hf
  obtain ⟨c,G,hg,he⟩ := truncate hf
  choose D hd hu using fun i ↦ reduction i (G i) (hg i)
  have hl : Linear D := by
    apply (linear_iff D).mpr
    refine ⟨2+c*33,Eventually.of_forall fun i ↦ budget (hd i) ?_⟩
    rw [Nat.add_mul]
    refine Nat.add_le_add_left ?_ _
    simp only [envelope,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X]
    apply Nat.mul_le_mul_left
    have := Gate128.key_lower i
    omega
  have hh := negligible_polynomial_mul (h D hl) (envelope 4)
  refine negligible_of_eventuallyLE ?_ hh
  filter_upwards [he] with i hi
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold uniformGap
  rw [← hi]
  refine (hu i).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact_mod_cast cost i

theorem of_uniform (h : Uniform) : Auxiliary := by
  intro F hf
  let D := fun i ↦ PublicLWE.mask i (F i)
  have hl : Linear D := by
    obtain ⟨c,hc⟩ := (linear_iff F).mp hf
    apply (linear_iff D).mpr
    refine ⟨2+c,hc.mono fun i hi ↦ ?_⟩
    rw [Nat.add_mul]
    exact IntervalCover.Circuit.Gates.Decode.random _ _ (fun a ↦
      LinearSwap.shifted_gates i (F i) (delta i (Swap.first i) a) hi)
  refine negligible_of_le ?_ (negligible_ofReal_add (h F hf) (h D hl))
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold PublicLWE.gap uniformGap ProbComp.boolDistAdvantage D
  rw [← probOutput_congr (rfl : true = true) (PublicLWE.random_eq i (F i)),
    probOutput_congr rfl (PublicLWE.uniform i (F i)),
    abs_sub_comm (Pr[= true | real (native i) (dimension i) (publicSamples i)
      (fresh i) >>= PublicLWE.mask i (F i)].toReal)]
  exact abs_sub_le _ _ _

theorem uniform_iff : Uniform ↔ Auxiliary := ⟨of_uniform,of_auxiliary⟩

/-! ## The degree-nineteen circular game under ordinary binary LWE -/

open KeyLinear (Linear Protected truncate)
open DigitSlice (Observers)

theorem zero_close (hl : Hard dimension) (F : Observers) (hf : Linear F) :
    negligible (fun i ↦ ENNReal.ofReal |score (zero (native i) (dimension i)
      (publicSamples i) (fresh i)) (F i) - score (GSWOneCircular.ideal (native i)
        (dimension i) (publicSamples i)) (F i)|) := by
  obtain ⟨c,G,hg,he⟩ := truncate hf
  refine negligible_of_eventuallyLE ?_ (NativeFlip.zero_to_ideal hl _ G hg)
  filter_upwards [he] with i hi
  rw [hi]

theorem real_iff (hl : Hard dimension) : Protected fresh ↔ Uniform := by
  constructor
  · intro h F hf
    refine negligible_of_le ?_ (negligible_ofReal_add (h F hf) (zero_close hl F hf))
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact abs_sub_le _ _ _
  intro h F hf
  refine negligible_of_le ?_ (negligible_ofReal_add (h F hf) (zero_close hl F hf))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (zero _ _ _ _) _)]
  exact abs_sub_le _ _ _

/-- The remaining public response is an ordinary LWE sample with
the rest of the real bootstrapping key as auxiliary input. Only the
comparison for the zero key uses ordinary binary LWE here. -/
theorem family_iff (hl : Hard dimension) :
    (Operational.Reusable fresh ∧ Protected fresh) ↔ Auxiliary := by
  rw [real_iff hl,uniform_iff]
  exact ⟨And.right,fun h ↦ ⟨Operational.native_correct,h⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LinearPublic
