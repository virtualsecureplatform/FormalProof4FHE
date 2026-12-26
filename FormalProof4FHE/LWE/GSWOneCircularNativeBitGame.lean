import FormalProof4FHE.LWE.GSWOneCircularNativeBitSide

/-! # One binary inner product for the complete stored game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)

open NativePad (length base hint test rate)
open NativeUnit (unitAt displacement)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## Equivalence to hiding one parity with an undisclosed position -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "scaleOK" => (atRoot k ≤ k)

attribute [local instance] NativeFlip.dim_ne

noncomputable def blind (d : offer) :=
  𝔼 i : Fin N, correlation k (fixed k d i)

noncomputable def mirror (d : offer) :=
  𝔼 i : Fin N, reference k (fixed k d i)

def Basic :=
  ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
    negligible (fun i ↦ ENNReal.ofReal |blind i (d i)|)

def WithSide :=
  ∀ (P : Polynomial ℕ) (p : ∀ i, Policy i), (∀ i, Fits i (p i) (P.eval i)) →
    (∀ᶠ i in atTop, Admits i (p i)) → Secure p

theorem position (d : offer) :
    ∃ i : Fin N, |blind k d| ≤ |correlation k (fixed k d i)| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ |correlation k (fixed k d i)|) Finset.univ_nonempty
  exact ⟨i,(Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun j _ ↦ hi j (Finset.mem_univ _))⟩

theorem basic_of_side (h : WithSide) : Basic := by
  intro P d hd
  choose j hj using fun i ↦ position i (d i)
  have ht := h P (fun i ↦ fixed i (d i) (j i)) (fun i _ _ _ ↦ hd i)
    (Eventually.of_forall fun i ↦ fixed_admits i _ _)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hj i)) ht

theorem mirror_iff (d : ∀ i, ViewObserver i) :
    negligible (fun i ↦ ENNReal.ofReal |blind i (d i)|) ↔
    negligible (fun i ↦ ENNReal.ofReal |mirror i (d i)|) := by
  apply NativeDouble.change_score
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativePad.rate_small
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [smaller,eventually_ge_atTop 4] with i hi hk
  exact ENNReal.ofReal_le_ofReal (uniform_average _ _ fun j ↦
    comparison i hi hk _ (fixed_admits i _ j))

theorem twice (d : offer) :
    mirror k d + mirror k d = 𝔼 i : Fin N, difference k d i := by
  rw [mirror,← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  rw [fixed_eq]
  ring

theorem mirror_eq (d : offer) :
    mirror k d + mirror k d = (𝔼 i : Fin N, score realView (bitShift k d i)) - score realView d := by
  rw [twice]
  simp only [difference,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

theorem once_bound (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) :
    |score (NativeUnit.once k) (test k d) -
      𝔼 i : Fin N, score realView (bitShift k d i)| ≤ rate k := by
  rw [NativeUnit.once_zero]
  refine uniform_average _ _ fun i ↦ ?_
  rw [NativeUnit.value,NativeUnit.public_test k (by omega)]
  exact NativeUnit.comparison k hk hk' _

theorem hidden_bound (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) :
    NativeUnit.gap k (test k d) ≤
      (rate k + rate k) + (|mirror k d| + |mirror k d|) := by
  have hh : |mirror k d + mirror k d| ≤ |mirror k d| + |mirror k d| := abs_add_le _ _
  rw [mirror_eq] at hh
  rw [NativeUnit.gap]
  refine (abs_sub_le _ _ _).trans ((add_le_add (once_bound k hk hk' _) ?_).trans
    (show rate k + ((|mirror k d| + |mirror k d|) + rate k) =
      rate k + rate k + (|mirror k d| + |mirror k d|) by ring).le)
  exact (abs_sub_le _ _ _).trans (add_le_add hh
    ((abs_sub_comm _ _).le.trans (NativeUnit.comparison k hk hk' d)))

theorem circular_of_basic (hl : Hard dimension) (h : Basic) : Circular := by
  apply (NativeUnit.circular_iff hl).mpr
  intro P d hd
  have ht := (mirror_iff d).mp (h P d hd)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add NativePad.rate_small NativePad.rate_small) (negligible_ofReal_add ht ht))
  filter_upwards [smaller,eventually_ge_atTop 4] with i hi hk
  exact ENNReal.ofReal_le_ofReal (hidden_bound i hi hk (d i))

theorem circular_iff_basic (hl : Hard dimension) : Circular ↔ Basic :=
  ⟨fun hc ↦ basic_of_side (secure_of_circular hl hc),circular_of_basic hl⟩

theorem circular_iff_side (hl : Hard dimension) : Circular ↔ WithSide :=
  ⟨secure_of_circular hl,fun h ↦ circular_of_basic hl (basic_of_side h)⟩

end

/-! ## The guessing experiment and its exact advantage -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "R" => ZMod (base k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "offer" => ViewObserver k

open NativePad (input)
open NativeDouble (noise)
local notation "Mask" => PlantedMasks.Mask k
local notation "tape" => ProbComp.sampleIID (count k) (noise k)

def toggle (i : Fin N) (s : Ks) : Ks := Function.update s i (!s i)

theorem involutive (i : Fin N) : Function.Involutive (toggle k i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [toggle,h]

noncomputable def oddWeight (i : Fin N) (h : V) : ℝ := if even k i h then 0 else 1

theorem fair_secret (i : Fin N) (C : Cmat) (t : Kp) :
    (𝔼 s : Ks, oddWeight k i (hint k C t s)) = 1/2 := by
  let G := fun s : Ks ↦ oddWeight k i (hint k C t s)
  have he (s : Ks) : G s + G (toggle k i s) = 1 := by
    have hm := Nat.mod_lt (LeftoverHash.binarySubsetSum C t i).val (by decide : 0 < 2)
    unfold G oddWeight
    simp only [parity_bit,toggle,Function.update_self]
    cases s i <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
    all_goals split_ifs <;> first | omega | norm_num
  have hv := Fintype.expect_equiv (Equiv.ofBijective (toggle k i) (involutive k i).bijective)
    (fun s ↦ G (toggle k i s)) G (fun _ ↦ rfl)
  have hu := Finset.expect_congr (s := Finset.univ) rfl (fun s _ ↦ he s)
  rw [Finset.expect_add_distrib,hv,Finset.expect_const Finset.univ_nonempty] at hu
  change (𝔼 s, G s) = _
  linarith

def query (i : Fin N) (D : Observer k) (s : Ks) (t : Kp) (C : Cmat) : ProbComp Bool := do
  let A ← $ᵗ Mask
  let e ← tape
  let z := fill k i (hint k C t s)
  test k (D z) (input k s t A e,C,z)

def check (i : Fin N) (D : Observer k) (s : Ks) (t : Kp) (C : Cmat) : ProbComp Bool :=
  if even k i (hint k C t s) then query k i D s t C
  else (! ·) <$> query k i D s t C

theorem query_eq (i : Fin N) (D : Observer k) (s : Ks) (t : Kp) (C : Cmat) :
    Pr[= true | query k i D s t C].toReal =
      given k (D (fill k i (hint k C t s))) s t C (fill k i (hint k C t s)) := by
  simp only [query,given,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem check_eq (i : Fin N) (D : Observer k) (s : Ks) (t : Kp) (C : Cmat) :
    Pr[= true | check k i D s t C].toReal =
      response k i D s t C + oddWeight k i (hint k C t s) := by
  simp only [check,response,sign,oddWeight]
  split
  · simp only [query_eq,one_mul,add_zero]
  rw [probOutput_not_map,Bool.not_true,IntervalCover.Circuit.Gates.Decode.complement,
    Sketch.accept,query_eq]
  ring

/-- The observer's answer is true for an even word and false for an
odd word. The challenge returns true exactly for a correct answer. -/
def game (p : Policy k) : ProbComp Bool := do
  let s ← $ᵗ Ks
  let t ← $ᵗ Kp
  let C ← $ᵗ (Cmat)
  check k (p t C).1 (p t C).2 s t C

theorem success (p : Policy k) :
    Pr[= true | game k p].toReal - 1/2 = correlation k p := by
  have he : (𝔼 s : Ks, 𝔼 t : Kp, 𝔼 C : (Cmat), oddWeight k (p t C).1 (hint k C t s)) = 1/2 := by
    rw [Finset.expect_comm]
    simp_rw [Finset.expect_comm (s := (Finset.univ : Finset Ks))
      (t := (Finset.univ : Finset (Cmat))),fair_secret]
    simp
  simp only [game,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,check_eq,Finset.expect_add_distrib,he,add_sub_cancel_right,
    correlation]

def reduce : ZMod (base k) →+* ZMod 2 :=
  ZMod.castHom (Nat.dvd_of_mod_eq_zero (NativeDouble.even_base k)) (ZMod 2)

theorem reduce_zero (x : R) : x.val % 2 = 0 ↔ reduce k x = 0 := by
  rw [← ZMod.val_eq_zero,reduce,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

/-- The actual challenge is one binary inner product plus one bit of
the encryption secret. In particular, it is linear over the two strings. -/
theorem linear_bit (i : Fin N) (C : Cmat) (s : Ks) (t : Kp) :
    even k i (hint k C t s) ↔
      (binaryEmbed t : Fin (length k) → ZMod 2) ⬝ᵥ (fun r ↦ reduce k (C r i)) +
        (binaryEmbed s i : ZMod 2) = 0 := by
  rw [even,reduce_zero,NativePad.hint,Pi.add_apply,map_add,LeftoverHash.binarySubsetSum,
    Finset.sum_apply,map_sum,dotProduct]
  have he (r : Fin (length k)) : reduce k ((if t r then C r else 0) i) =
      (binaryEmbed t r : ZMod 2) * reduce k (C r i) := by
    cases h : t r <;> simp [binaryEmbed,h]
  simp only [he]
  cases h : s i <;> simp [binaryEmbed,h]

attribute [local instance] NativeFlip.dim_ne

/-- No side information or position is disclosed to d in this game. -/
def single (d : offer) : ProbComp Bool := do
  let i ← $ᵗ Fin N
  game k (fixed k d i)

theorem single_eq (d : offer) :
    Pr[= true | single k d].toReal - 1/2 = blind k d := by
  unfold single
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card,
    ← Finset.expect_const (ι := Fin N) Finset.univ_nonempty (1/2:ℝ),
    ← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun _ _ ↦ success k _

theorem circular_iff_single (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal |Pr[= true | single i (d i)].toReal - 1/2|) := by
  simp only [single_eq]
  exact circular_iff_basic hl

theorem circular_iff_game (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (p : ∀ i, Policy i), (∀ i, Fits i (p i) (P.eval i)) →
      (∀ᶠ i in atTop, Admits i (p i)) →
        negligible (fun i ↦ ENNReal.ofReal |Pr[= true | game i (p i)].toReal - 1/2|) := by
  simp only [success]
  exact circular_iff_side hl

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBit
