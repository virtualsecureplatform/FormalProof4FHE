import FormalProof4FHE.LWE.GSWOneCircularNativeCliqueGame

/-! # Circular security and a hidden change on one pair of controls -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeClique
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (observeBody reserve record restore)
open NativeXor (Fits val bit)
open GSWBinaryRandomization (Monomial monomialValue)
open Parity (combine flipBy)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## A single hidden pair in an otherwise genuine key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "Pair" => Fin (dimension k) × Fin (dimension k)

attribute [local instance] NativeFlip.dim_ne
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def addPair (p : Pair) := increment k (min p.1 p.2,max p.1 p.2)

theorem invalid (p : Pair) (h : ¬p.1 < p.2) : increment k p = 0 := by
  have ha (m : Monomial N) : pairAt k m ≠ some p := by
    cases m with
    | zero | linear => simp [pairAt]
    | quadratic i j =>
      rcases lt_trichotomy i j with hij|he|hji
      · rw [pairAt,ite_eq_right hij.ne,min_eq_left hij.le,max_eq_right hij.le]
        intro he
        rw [← Option.some.inj he] at h
        exact h hij
      · simp [pairAt,he]
      rw [pairAt,ite_eq_right hji.ne',min_eq_right hji.le,max_eq_left hji.le]
      intro he
      rw [← Option.some.inj he] at h
      exact h hji
  funext c
  simp [increment,ha]

theorem reached (p : Pair) : ∃ j : Pair, addPair k j = increment k p := by
  by_cases h : p.1 < p.2
  · exact ⟨p,by rw [addPair,min_eq_left h.le,max_eq_right h.le]⟩
  refine ⟨(p.1,p.1),?_⟩
  simp only [addPair,min_self,max_self,invalid k p h]
  exact invalid k _ (lt_irrefl _)

noncomputable def hidden (f : ViewObserver k) :=
  |(𝔼 p, outcome k f (addPair k p)) - outcome k f 0|

theorem hidden_move (f : ViewObserver k) (z : Body) :
    hidden k (moved k f z) =
      |NativeUnit.step (addPair k) (outcome k f) z - outcome k f z| := by
  simp only [hidden,compose,add_zero,NativeUnit.step,add_comm _ z]

theorem range (f : ViewObserver k) (z : Body) : 0 ≤ outcome k f z ∧ outcome k f z ≤ 1 := by
  rw [← applied]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

theorem control (f : ViewObserver k) (U : Finset Pos) :
    ∃ z, (gap k U f)^4 ≤ 20 * (N:ℝ)^10 * hidden k (moved k f z) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ hidden k (moved k f z)) Finset.univ_nonempty
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun j : Pair × Body ↦ |outcome k f j.2 - outcome k f (j.2 + increment k j.1)|)
    Finset.univ_nonempty
  let d := |outcome k f p.2 - outcome k f (p.2 + increment k p.1)|
  have h : gap k U f ≤ (N:ℝ)^2*d := by
    have hu : U.card ≤ N := (Finset.card_le_univ U).trans (Fintype.card_fin N).le
    refine (finite k U f (abs_nonneg _) (fun i v ↦ hp (i,v) (Finset.mem_univ _))).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr hu) 2) (abs_nonneg _)
  have hh : d^4 ≤ 20*((N:ℝ)^2)*hidden k (moved k f z) := by
    obtain ⟨i,hi⟩ := reached k p.1
    have he := NativeUnit.directed (addPair k) (outcome k f) (range k f)
      (fun x ↦ (hidden_move k f x).symm.le.trans (hz x (Finset.mem_univ _))) i p.2
    rw [hi,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← sq] at he
    rw [show d = |outcome k f (p.2 + increment k p.1) - outcome k f p.2| from abs_sub_comm _ _,
      Even.pow_abs (by decide : Even 4)]
    exact he
  refine ⟨z,(pow_le_pow_left₀ (abs_nonneg _) h 4).trans ?_⟩
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((N:ℝ)^2)^4)).trans ?_
  exact le_of_eq (by ring)

theorem from_circular (hl : Hard dimension) (h : Circular)
    (P : Polynomial ℕ) (f : ∀ i, ViewObserver i) (hf : Small f P) :
    negligible (fun i ↦ ENNReal.ofReal (hidden i (f i))) := by
  have he (i : ℕ) : ∃ p, hidden i (f i) ≤
      |outcome i (f i) (addPair i p) - score
        (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f i)| +
      |outcome i (f i) 0 - score
        (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f i)| := by
    let a := score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (f i)
    obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
      (fun p ↦ |outcome i (f i) (addPair i p) - a|) Finset.univ_nonempty
    refine ⟨p,(abs_sub_le _ a _).trans (add_le_add ?_ (abs_sub_comm _ _).le)⟩
    conv_lhs => arg 1; rhs; rw [← Finset.expect_const
      (ι := Fin (dimension i) × Fin (dimension i)) Finset.univ_nonempty a]
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hp)
  choose p hp using he
  have hm : Small (fun i ↦ moved i (f i) (addPair i (p i))) (queryPoly P) :=
    fun i ↦ gates i P _ (hf i) _
  refine negligible_of_le ?_ (negligible_ofReal_add
    (NativeFlip.real_to_ideal hl h _ _ hm) (NativeFlip.real_to_ideal hl h P f hf))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [applied,real_eq i (f i),moved,NativeShift.shift_ideal]
  exact hp i

end

/-! ## An equivalent game with one hidden translation of the real stored view -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Complement (real_score zero_score)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

local notation "Pair" => Fin (dimension k) × Fin (dimension k)

attribute [local instance] NativeFlip.dim_ne
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def perturb : ProbComp (View k) := do
  let p ← $ᵗ (Pair)
  let X ← realView
  return save (unpack (native k) (publicSamples k) (n := N) X + (0,addPair k p))

theorem perturb_score (f : ViewObserver k) :
    score (perturb k) f = 𝔼 p, outcome k f (addPair k p) := by
  simp_rw [← applied]
  simp only [score,perturb,moved,bind_assoc,LawfulMonad.pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  rfl

theorem hidden_eq (f : ViewObserver k) :
    hidden k f = |score (perturb k) f - score realView f| := by
  rw [real_eq,perturb_score,hidden]

theorem of_hidden (hl : Hard dimension)
    (h : ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (hidden i (f i)))) :
    Circular := by
  have hu : ∀ᶠ i in atTop, 2 * reserve i ≤ (Finset.univ : Finset (Fin (dimension i))).card := by
    filter_upwards [NativeBand.block_room] with i hi
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  rw [circular_iff hl (fun _ ↦ Finset.univ) hu]
  intro P f hf
  choose z hz using fun i ↦ control i (f i) Finset.univ
  have hm : Small (fun i ↦ moved i (f i) (z i)) (queryPoly P) :=
    fun i ↦ gates i P _ (hf i) _
  apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
  apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
  refine negligible_of_le ?_ (scaled (20*size^10) (h _ _ hm))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_pow,← pow_mul]
  exact hz i

theorem circular_iff_pair (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal |score (perturb i) (f i) -
        score (GSWOneCircular.real (native i) (dimension i) (publicSamples i) (fresh i)) (f i)|) := by
  simp_rw [← hidden_eq]
  exact ⟨from_circular hl,of_hidden hl⟩

theorem public_eq (p : Pair) (i : Fin pub) : addPair k p (row i) = 0 := by
  simp [addPair,increment,publicColumn,shape,GSWMixedRandomization.jointShape,
    pairAt]

theorem direct (p : Pair) (i : Pos) (d : Fin Wg) :
    addPair k p (levelRow k (i,0) d) = 0 := by
  simp [addPair,increment,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,pairAt,selfKeyPosition_selfKeyColumn]

theorem product (p : Pair) (i j : Pos) (d : Fin Wg) :
    addPair k p (levelRow k (i,j.succ) d) =
      if i ≠ j ∧ (min i j,max i j) = (min p.1 p.2,max p.1 p.2) then (2:R)^d.val else 0 := by
  by_cases h : i = j
  · subst j
    simp [addPair,increment,levelRow,shape,GSWMixedRandomization.jointShape,
      GSWBinaryRandomization.selfKeyShape,pairAt,selfKeyPosition_selfKeyColumn]
  simp [addPair,increment,levelRow,shape,GSWMixedRandomization.jointShape,
    GSWBinaryRandomization.selfKeyShape,pairAt,selfKeyPosition_selfKeyColumn,
    h,GSWMixedStoredView.weight,GSWMixedRandomization.jointWeight,
    GSWBinaryRandomization.selfKeyWeight,TFHE.Gadget.Base.gadget]
  rfl

theorem diagonal (i : Pos) : addPair k (i,i) = 0 := by
  simpa only [addPair,min_self,max_self] using invalid k (i,i) (lt_irrefl _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeClique
