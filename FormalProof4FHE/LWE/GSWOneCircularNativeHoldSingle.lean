import FormalProof4FHE.LWE.GSWOneCircularNativeHoldControl

/-! # An ordinary noisy challenge with all other offsets present -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHold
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

open NativeNoisy (test sample base length hint rate)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeBias (uniform_average)
open NativePad (encode freshAt fresh_eq)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full

/-! ## Translating or resampling the single challenged hint word -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Δ" => NativePad.base k
local notation "R" => ZMod (base k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
open NativeNoisy (shown convert)
open NativePad (mark markBatch field)

def moveHint (F : NativeNoisy.Test k) (z : V) : NativeNoisy.Test k := fun p ↦ F (p.1,p.2.1,p.2.2 + z)

def displacement (z : V) : Obs := markBatch k (shown k z)

theorem mark_add (hk : 6 ≤ k) (x z : V) (u : Option (Fin N)) (c : Fin M) :
    mark k (shown k (x + z)) u c =
      mark k (shown k x) u c + mark k (shown k z) u c := by
  unfold mark
  cases field k c with
  | none => simp
  | some p =>
    obtain ⟨i,j,l⟩ := p
    by_cases hu : Fin.cases none some j = u
    · simp only [ite_eq_left hu,shown]
      split
      · simp
      simp only [Pi.add_apply,mul_add,NativeNoisy.lift_eq k hk,map_add]
    simp only [ite_eq_right hu,add_zero]

theorem displacement_add (hk : 6 ≤ k) (x z : V) :
    displacement k (x+z) = displacement k x + displacement k z := by
  apply Prod.ext
  · exact funext fun i ↦ funext fun c ↦ mark_add k hk x z (some i) c
  exact funext fun c ↦ mark_add k hk x z none c

theorem public_test (hk : 6 ≤ k) (d : offer) (z : V) :
    moveHint k (test k d) z = test k (NativeShift.shifted k d (displacement k z)) := by
  have he (x : V) :
      markBatch k (shown k (x+z)) = markBatch k (shown k x) + displacement k z :=
    displacement_add k hk x z
  funext p
  simp only [moveHint,test,NativeShift.shifted,unpack,readView_storeTranscript,convert,he]
  simp only [← add_assoc,add_right_comm _ (displacement k z)]

theorem twice_hint (F : NativeNoisy.Test k) (u v : V) :
    moveHint k (moveHint k F v) u = moveHint k F (u + v) := by
  funext p
  simp [moveHint,add_assoc]

def word (i : Fin N) (z : R) : V := Pi.single i z

theorem word_add (i : Fin N) (u v : R) : word k i (u+v) = word k i u + word k i v := by
  funext j
  by_cases hj : j = i <;> simp [hj,word]

theorem word_update (h : V) (i : Fin N) (z : R) :
    h + word k i z = Function.update h i (h i + z) := by
  funext j
  by_cases hj : j = i <;> simp [hj,word]

theorem hint_add (i : Fin N) (s : Ks) (t : Kp) (C : Cmat) (η : V) :
    hint k C t (assign k i true s) η =
      hint k C t (omitAt k i s) η + word k i (Δ:R) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [NativeNoisy.hint,NativeNoisy.offset,Pi.add_apply,binaryEmbed,word,assign,omitAt,
      Function.update_self,Pi.single_eq_same,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_zero]
    abel
  simp [NativeNoisy.hint,NativeNoisy.offset,binaryEmbed,word,assign,omitAt,hj]

/-- At i the sample has no offset. All other n−1 words use the actual
secret bits. -/
def ordinary (i : Fin N) : ProbComp (NativeNoisy.Sample k) := sample k (omitAt k i)

def random (i : Fin N) : ProbComp (NativeNoisy.Sample k) := do
  let p ← ordinary k i
  let r ← $ᵗ R
  return (p.1,p.2.1,Function.update p.2.2 i r)

theorem positive (i : Fin N) (F : NativeNoisy.Test k) :
    score (sample k (assign k i true)) F =
      score (ordinary k i) (moveHint k F (word k i (Δ:R))) := by
  simp only [score,ordinary,sample,NativeNoisy.fixed,bind_assoc,LawfulMonad.pure_bind,
    moveHint,hint_add]

theorem random_mean (i : Fin N) (F : NativeNoisy.Test k) :
    score (random k i) F = 𝔼 u, score (ordinary k i) (moveHint k F (word k i u)) := by
  simp only [score,random,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← HelperEntropy.exchange]
  refine congrArg (expectation _) ?_
  funext p
  symm
  refine Fintype.expect_equiv (Equiv.addLeft (p.2.2 i)) _ _ fun u ↦ ?_
  simp only [moveHint,word_update,Equiv.coe_addLeft]

theorem random_move (i : Fin N) (F : NativeNoisy.Test k) (z : R) :
    score (random k i) (moveHint k F (word k i z)) = score (random k i) F := by
  rw [random_mean,random_mean]
  refine Fintype.expect_equiv (Equiv.addRight z) _ _ fun u ↦ ?_
  rw [twice_hint,← word_add]
  rfl

end

/-! ## An ordinary noisy challenge with all other offsets present -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "Δ" => NativePad.base k
local notation "R" => ZMod (base k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

open NativeNoisy (comparison rate_small)

noncomputable def gap (d : offer) (i : Fin N) :=
  |score (ordinary k i) (test k d) - score (random k i) (test k d)|

def Secure :=
  ∀ (P : Polynomial ℕ) (d : ∀ k, ViewObserver k), Small d P → ∀ j : Index,
    negligible (fun k ↦ ENNReal.ofReal (gap k (d k) (j k)))

theorem ordinary_close (hk : 6 ≤ k) (d : offer) (i : Fin N) :
    |score (ordinary k i) (test k d) - score idealView d| ≤
      rate k + |mean k d (omitAt k i)| := by
  rw [mean_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add (comparison k hk d (omitAt k i)) le_rfl)

theorem ordinary_small (h : Ideal) (P : Polynomial ℕ) (d : ∀ k, ViewObserver k) (hd : Small d P)
    (j : Index) :
    negligible (fun k ↦ ENNReal.ofReal |score (ordinary k (j k)) (test k (d k)) -
      score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) (d k)|) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add rate_small (h P d hd j))
  filter_upwards [eventually_ge_atTop 6] with i hi
  exact ENNReal.ofReal_le_ofReal (ordinary_close i hi (d i) (j i))

theorem random_bound (d : offer) (i : Fin N) :
    ∃ z : Obs, 6 ≤ k → |score (random k i) (test k d) - score idealView d| ≤
      |score (ordinary k i) (test k (shifted k d z)) - score idealView (shifted k d z)| := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ |score (ordinary k i) (moveHint k (test k d) (word k i v)) - score idealView d|)
    Finset.univ_nonempty
  refine ⟨displacement k (word k i u),fun hk ↦ ?_⟩
  rw [shift_ideal,← public_test k hk,random_mean]
  conv_lhs => rw [← Finset.expect_const (ι := R) Finset.univ_nonempty (score idealView d)]
  refine uniform_average _ _ fun v ↦ ?_
  exact hu v (Finset.mem_univ _)

theorem secure_of_ideal (h : Ideal) : Secure := by
  intro P d hd j
  choose z hz using fun i ↦ random_bound i (d i) (j i)
  have he := ordinary_small h _ _ (translate_small P d hd z) j
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (ordinary_small h P d hd j) he)
  filter_upwards [eventually_ge_atTop 6] with i hi
  apply ENNReal.ofReal_le_ofReal
  have ha := hz i hi
  rw [abs_sub_comm (score (random i (j i)) _)] at ha
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl ha)

def bump (i : Fin N) := displacement k (word k i (Δ:R))

theorem change_le (hk : 6 ≤ k) (d : offer) (i : Fin N) :
    |change k d i (omitAt k i)| ≤ (rate k + rate k) +
      (gap k (shifted k d (bump k i)) i + gap k d i) := by
  let a := score (sample k (assign k i true)) (test k d)
  let b := score (sample k (assign k i false)) (test k d)
  have hp : |a - b| ≤ gap k (shifted k d (bump k i)) i + gap k d i := by
    unfold gap bump a b
    rw [← public_test k hk,random_move,positive,
      abs_sub_comm (score (ordinary k i) (test k d))]
    exact abs_sub_le _ _ _
  rw [change_eq]
  refine (abs_sub_le _ (a - b) 0 |>.trans ?_) |> fun h ↦ by simpa using h
  rw [sub_zero (a-b)]
  refine add_le_add ?_ ?_
  · rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_sub_comm]; exact comparison k hk d _)
      (by rw [abs_sub_comm]; exact comparison k hk d _))
  exact hp

theorem stable_of_secure (h : Secure) : Stable := by
  intro P d hd j
  have he := h _ _ (translate_small P d hd (fun i ↦ bump i (j i))) j
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add rate_small rate_small) (negligible_ofReal_add he (h P d hd j)))
  filter_upwards [eventually_ge_atTop 6] with i hi
  exact ENNReal.ofReal_le_ofReal (change_le i hi (d i) (j i))

theorem circular_iff_single (hl : Hard dimension) : Circular ↔ Secure :=
  ⟨fun hc ↦ secure_of_ideal (ideal_of_circular hl hc),
    fun h ↦ circular_of_stable hl (stable_of_secure h)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHold
