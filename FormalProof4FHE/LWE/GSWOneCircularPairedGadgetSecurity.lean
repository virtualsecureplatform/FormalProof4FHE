import FormalProof4FHE.LWE.GSWOneCircularPairedGadgetShifts

/-! # Stored mask translations with exceptional coordinates -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedGadget

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Small width)
open StoredParity.Circuit
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

open NativeLinearHint (test offset coeffs)
open PairedCompression (Covers translated correction)
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

/-! ## One simultaneous mask shift per secret index -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "K" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

/-- One public shift per index outside S. It applies to the entire mask,
including all levels and control columns simultaneously. -/
def Stable (P H : Box) (S : Finset (Pos)) (d : offer) : Prop :=
  ∀ j ∉ S, ∀ (A : Mask) (b : Body),
    accept (d (save (A + (P j - H j),b))) = accept (d (save (A,b)))

theorem stable_noise (P H : Box) (S : Finset (Pos)) (d : offer) (h : Stable k P H S d)
    (j : Pos) (hj : j ∉ S) (A : Mask) (b : Body) :
    afterNoise k d (A + (P j - H j)) b = afterNoise k d A b := by
  simp only [afterNoise,Sketch.accept,PartialSearch.event]
  apply congrArg (BoundedMoment.expectation _)
  funext e
  exact h j hj _ _

def part (P H : Box) (S : Finset (Pos)) (s : K) : Mask :=
  ∑ j ∈ S, if s j then P j - H j else 0

theorem part_full (P H : Box) (s : K) :
    part k P H Finset.univ s = transposed P s - transposed H s := by
  ext i c
  simp only [part,Matrix.sum_apply,transposed,of_apply,Matrix.sub_apply,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by cases hj : s j <;> simp [binaryEmbed,hj]

theorem erase (P H : Box) (S : Finset (Pos)) (d : offer) (h : Stable k P H S d)
    (s : K) (A : Mask) (b : Body) :
    afterNoise k d (A + (transposed P s - transposed H s)) b =
      afterNoise k d (A + part k P H S s) b := by
  have eraseSum (T : Finset (Pos)) (ht : Disjoint S T) (B : Mask) :
      afterNoise k d (B + part k P H T s) b = afterNoise k d B b := by
    induction T using Finset.induction_on with
    | empty => simp [part]
    | @insert j T hj ih =>
      obtain ⟨hx,ht⟩ := Finset.disjoint_insert_right.mp ht
      rw [part,Finset.sum_insert hj,add_comm (if s j then P j - H j else 0),
        ← add_assoc]
      cases he : s j
      · simp only [Bool.false_eq_true,ite_false,add_zero]
        exact ih ht
      simp only [ite_true]
      rw [stable_noise k P H S d h j hx]
      exact ih ht
  have he : part k P H S s + part k P H Sᶜ s = part k P H Finset.univ s := by
    unfold part
    rw [← Finset.sum_union (disjoint_compl_right),Finset.union_compl]
  rw [← part_full,← he,← add_assoc,eraseSum _ disjoint_compl_right]

end

/-! ## Stored-key security with a small set of exceptional directions -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Q" => ZMod (modulus k)
local notation "K" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "offer" => ViewObserver k

variable {r w : ℕ}
local notation "Y" => Matrix (Fin (dimension k)) (Fin r) (ZMod (modulus k))
local notation "D" => Fin (dimension k) → Matrix (Fin r) (Fin (count k)) (ZMod (modulus k))
local notation "Switch" => Fin (count k) → Bool

theorem room (S : Finset (Pos)) (hr : S.card + (k+1)^2*r ≤ w) :
    Fintype.card ((S → Bool) × (Fin r → Q)) ≤ 2^w := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Fintype.card_fun,ZMod.card,Fintype.card_fin]
  unfold modulus
  change 2^S.card * (2^((k+1)^2))^r ≤ 2^w
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hr

theorem short (P : Box) (U : Y) (V : D) (S : Finset (Pos)) (d : offer)
    (hr : S.card + (k+1)^2*r ≤ w)
    (h : Stable k P (projected k U V) S d) :
    ShortAt k (2^w) (reroute k P (projected k U V)) d := by
  refine ⟨(S → Bool) × (Fin r → Q),inferInstance,fun s ↦
    (fun j ↦ s j,binaryEmbed s ᵥ* U),room k S hr,?_⟩
  intro s t he
  funext A b
  have hp : part k P (projected k U V) S s = part k P (projected k U V) S t := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : s j = t j := congrFun (congrArg Prod.fst he) ⟨j,hj⟩
    rw [hj']
  have hx (x : K) : displaced k (reroute k P (projected k U V)) d x A b =
      afterNoise k d (A + times (projected k U V) x + part k P (projected k U V) S x) b := by
    rw [displaced,transposed_eq,add_comm (_ - _),← add_assoc,erase k _ _ S d h]
  rw [hx,hx,hp,depends k U V s t (congrArg Prod.snd he)]

def Directions (w : ℕ) (d : offer) : Prop :=
  ∃ (a : Switch) (S : Finset (Pos)) (l : ℕ)
      (U : Matrix (Fin N) (Fin l) Q) (V : Pos → Matrix (Fin l) (Fin M) Q),
    S.card + (k+1)^2*l ≤ w ∧
    Stable k (strip k (orient k a)) (projected k U V) S d

theorem original (hl : Hard cubic) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Directions i ((i+1)^5/2) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply secure hl P d hd
  filter_upwards [h] with i hi
  obtain ⟨a,S,l,U,V,hr,ha⟩ := hi
  exact ⟨_,_,represents i _ _ (strip_represents i _ _ (orientation i a)),
    short i _ U V S _ hr ha⟩

end

/-! ## Individual acceptance probabilities on the stored masks -/

section

variable (k : ℕ)
local notation "K" => Bits (dimension k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Box" => NativeTranspose.Interior k
local notation "Obs" => HelperEntropy.Observation k
local notation "Tag" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
theorem displaced_score (Z : Box) (J : Mask) (d : offer) (s t : K) :
    score (NativeHints.translated k s (transposed Z t - J,0)) d =
      𝔼 A, displaced k Z d t (A - J) (binaryEmbed s ᵥ* A) := by
  simp only [Extrapolate.score,NativeHints.translated,Tangent.Twin.fixed,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,BoundedMoment.expectation_pure,displaced,
    afterNoise,Sketch.accept,Prod.mk_add_mk,add_zero]
  have h (A : Mask) : A + (transposed Z t - J) = A - J + transposed Z t := by abel
  simp only [h]

theorem genuine (Z : Box) (J : Mask) (hz : Represents k Z J) (d : offer) (s : K) :
    observe k d s s = score (NativeHints.translated k s (transposed Z s - J,0)) d := by
  rw [NativePad.fresh_eq,displaced_score]
  symm
  apply Fintype.expect_equiv (Equiv.addRight (transposed Z s - J - (Tag s).1))
  intro A
  have hm : binaryEmbed s ᵥ* (transposed Z s - J - (Tag s).1) = -(Tag s).2 := by
    rw [vecMul_sub,vecMul_sub,exchange,hz s,NativeLinearHint.stamp_mask,
      NativeLinearHint.stamp_body]
    abel
  have ha : A + (transposed Z s - J - (Tag s).1) + (Tag s).1 = A - J + transposed Z s := by
    abel
  have hb (e : Body) : binaryEmbed s ᵥ* A + -(Tag s).2 + e + (Tag s).2 =
      binaryEmbed s ᵥ* A + e := by abel
  have ht (X : Obs) : X + Tag s = (X.1 + (Tag s).1,X.2 + (Tag s).2) := rfl
  simp only [displaced,afterNoise,Sketch.accept,NativePad.freshAt,NativePad.encode,
    Equiv.coe_addRight,vecMul_add,hm,ht,ha,hb]

theorem small_family (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (w : ℕ → ℕ) (hw : ∀ᶠ i in atTop, w i + NativeHints.reserve i ≤ dimension i)
    (hz : ∀ᶠ i in atTop, ∃ Z J, Represents i Z J ∧ ShortAt i (2^(w i)) Z (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (NativeHints.actualGap i (d i))) := by
  obtain ⟨ε,he,h⟩ := NativeHints.stored_bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hz,hw,h] with i hi hw' hb
  obtain ⟨Z,J,hr,I,hI,z,hc,hs⟩ := hi
  have hfit : 2 * Fintype.card I ≤ NativeHints.budget i := by
    apply (Nat.mul_le_mul_left 2 hc).trans
    rw [← pow_succ',NativeHints.budget]
    apply Nat.pow_le_pow_right (by decide)
    unfold NativeHints.reserve at hw'
    unfold HelperEntropy.remaining
    omega
  let r := Function.invFun z
  let B := fun l ↦ (transposed Z (r l) - J,(0 : Fin (count i) → ZMod (modulus i)))
  have hu (s : Bits (dimension i)) :
      observe i (d i) s s = score (NativeHints.translated i s (B (z s))) (d i) := by
    rw [genuine i Z J hr]
    unfold B
    rw [displaced_score,displaced_score,hs (r (z s)) s (Function.invFun_eq ⟨s,rfl⟩)]
  have h₁ := hb I hfit z B (fun _ ↦ d i) (fun _ ↦ hd i)
  have h₂ := hb I hfit z (fun _ ↦ stamp (native i) (publicSamples i) (blank i))
    (fun _ ↦ d i) (fun _ ↦ hd i)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Finset.expect_add_distrib,NativeHints.actualGap]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [hu,NativeHints.as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

theorem native_budget (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (w : ℕ → ℕ) (hw : ∀ᶠ i in atTop, w i + NativeHints.reserve i ≤ dimension i)
    (h : ∀ᶠ i in atTop, Directions i (w i) (d i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeHints.actual_le i _))
    (small_family hl P d hd w hw ?_)
  filter_upwards [h] with i hi
  obtain ⟨a,S,l,U,V,hr,ha⟩ := hi
  exact ⟨_,_,represents i _ _ (strip_represents i _ _ (orientation i a)),
    short i _ U V S _ hr ha⟩

end

/-! ## One simultaneous translation in each selected original control -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open NativePad (field mark)
local notation "Group" => Finset (Fin (dimension k))

/-- For internal products choose the owner. For cross terms choose the exterior bit. -/
def choose (T : Group) (c : Col) : Bool :=
  match field k c with
  | none => false
  | some (i,v,_) => if i ∈ T then Fin.cases false (fun j ↦ decide (j ∈ T)) v else true

/-- A single shift of the control for j. It is zero on public samples,
on other controls, on direct and diagonal columns, and outside T. -/
def direction (T : Group) (j : Pos) : Mask := Matrix.of fun x c ↦
  match field k c with
  | none => 0
  | some (i,v,l) =>
    if i = j ∧ Fin.cases none some v = some x ∧ x ∈ T ∧ j ≠ x then (2:Q)^l.val else 0

theorem direction_eq (T : Group) (j : Pos) (hj : j ∈ T) :
    strip k (orient k (choose k T)) j = direction k T j := by
  ext x c
  simp only [strip,orient,offset,coeffs,choose,direction,mark,of_apply]
  cases field k c with
  | none => simp
  | some p =>
    obtain ⟨i,v,l⟩ := p
    cases v using Fin.cases with
    | zero => simp
    | succ u =>
      by_cases he : j = x
      · subst x
        simp
      by_cases hi : i = j
      · subst i
        by_cases hu : u = x
        · subst u
          by_cases hx : x ∈ T <;> simp [hj,hx,he,Ne.symm he]
        by_cases ht : u ∈ T <;> simp [hj,ht,hu,he,Ne.symm he]
      by_cases ht : i ∈ T <;> by_cases hu : u ∈ T <;>
        simp [ht,hu,he,Ne.symm hi] <;> grind

def Blocks (d : offer) (T : Group) : Prop :=
  ∀ j ∈ T, ∀ (A : Mask) (b : Body),
    accept (d (save (A + direction k T j,b))) = accept (d (save (A,b)))

theorem directions (d : offer) (T : Group) (hd : Blocks k d T) :
    Directions k (Tᶜ).card d := by
  refine ⟨choose k T,Tᶜ,0,0,fun _ ↦ 0,by simp,?_⟩
  intro j hj A b
  have ht : j ∈ T := by simpa using hj
  rw [direction_eq k T j ht]
  simpa [projected] using hd j ht A b

theorem block (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤ (T i).card)
    (h : ∀ᶠ i in atTop, Blocks i (d i) (T i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  refine native_budget hl P d hd (fun i ↦ ((T i)ᶜ).card) ?_
    (h.mono fun i hi ↦ directions i _ _ hi)
  filter_upwards [ht] with i hi
  rw [Finset.card_compl,Fintype.card_fin]
  have := Finset.card_le_univ (T i)
  rw [Fintype.card_fin] at this
  omega

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedGadget
