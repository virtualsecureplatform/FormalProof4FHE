import FormalProof4FHE.LWE.GSWOneCircularNativeMirrorReflection

/-! # Stable translations of masks and responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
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
open NativeClique (addPair outcome)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank levelRow)
open GSWQuadraticPreimageGSW

/-! ## A single fixed bit of a single public mask -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "row" => publicColumn (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Pos" => Fin (dimension k)
local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)

local notation "fullVec" => binaryEmbed («R» := ZMod (modulus k)) (fun _ : Fin (dimension k) ↦ true)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

local notation "hi" => ((modulus k / 2 : ℕ) : ZMod (modulus k))
abbrev MapRaw := (∀ i, HelperEntropy.Observation i)
abbrev MapMask := (∀ i, PlantedMasks.Mask i)
abbrev MapPos := (∀ i, Fin (dimension i))

noncomputable def dist (f : ViewObserver k) (z : Raw) :=
  |value k f z - value k f 0|

def Stable (Z : MapRaw) := ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i),
    Small f P → negligible (fun i ↦ ENNReal.ofReal (dist i (f i) (Z i)))

theorem stable_of_circular (hl : Hard dimension) (hc : Circular) (Z : MapRaw) :
    Stable Z := by
  intro P f hf
  have ht : Small (fun i ↦ shifted i (f i) (Z i)) (queryPoly P) :=
    fun i ↦ shifted_gates i P _ (hf i) _
  refine negligible_of_le ?_ (negligible_ofReal_add
    (NativeFlip.real_to_ideal hl hc _ _ ht) (NativeFlip.real_to_ideal hl hc P f hf))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [dist,value_zero,value,shift_ideal,abs_sub_comm (score _ (f i))]
  exact abs_sub_le _ _ _

theorem stable_add (Y Z : MapRaw) (h : Stable Y) (g : Stable Z) :
    Stable (fun i ↦ Y i + Z i) := by
  intro P f hf
  have ht : Small (fun i ↦ shifted i (f i) (Z i)) (queryPoly P) :=
    fun i ↦ shifted_gates i P _ (hf i) _
  refine negligible_of_le ?_ (negligible_ofReal_add (h _ _ ht) (g _ _ hf))
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [dist,compose,zero_add]
  exact abs_sub_le _ _ _

theorem stable_neg (Z : MapRaw) (h : Stable Z) : Stable (fun i ↦ -Z i) := by
  intro P f hf
  have ht : Small (fun i ↦ shifted i (f i) (-Z i)) (queryPoly P) :=
    fun i ↦ shifted_gates i P _ (hf i) _
  refine negligible_of_le ?_ (h _ _ ht)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [dist,compose,zero_add,add_neg_cancel]
  exact (abs_sub_comm _ _).le

theorem stable_linear (Z : MapRaw) (h : Stable Z) : Stable (fun i ↦ linear i (Z i)) := by
  intro P f hf
  have ht : Small (fun i ↦ reflect i (f i)) (budget P) := fun i ↦ gates i P _ (hf i)
  refine negligible_of_le ?_ (h _ _ ht)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [dist,dist,symmetry,value_zero,value_zero,invariant]

theorem stable_body (E : MapMask) (h : Stable (fun i ↦ (E i,0))) :
    Stable (fun i ↦ (0,-(binaryEmbed («R» := ZMod (modulus i))
      (fun _ : Fin (dimension i) ↦ true) ᵥ* E i))) := by
  have hh := stable_add _ _ (stable_linear _ h) h
  simpa only [linear,Prod.mk_add_mk,neg_add_cancel,zero_sub,add_zero] using hh

def high (a : Fin pub) : Body := Pi.single (row a) hi

def cell (p : Pos) (a : Fin pub) : Mask := NativeFixedBody.patch k p (high k a)

theorem cell_apply (p i : Pos) (a : Fin pub) (j : Fin M) :
    cell k p a i j = if i = p ∧ j = row a then hi else 0 := by
  by_cases h : i = p
  · subst i
    simp [cell,NativeFixedBody.patch,high,Pi.single_apply]
  simp [cell,NativeFixedBody.patch,h]

theorem column_sum (p : Pos) (a : Fin pub) : fullVec ᵥ* cell k p a = high k a :=
  NativeFixedBody.inserted k p _ rfl _

theorem of_response (hl : Hard dimension) (a : NativePublic.Index)
    (h : Stable (fun i ↦ (0,high i (a i)))) : Circular := by
  apply (NativeHalf.circular_iff hl a).mpr
  intro P f hf
  refine negligible_of_le ?_ (h P f hf)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [dist,value_zero,abs_sub_comm]
  exact le_rfl

theorem circular_iff_column (hl : Hard dimension) (a : NativePublic.Index) (E : MapMask)
    (he : ∀ i, binaryEmbed («R» := ZMod (modulus i))
      (fun _ : Fin (dimension i) ↦ true) ᵥ* E i = high i (a i)) :
    Circular ↔ Stable (fun i ↦ (E i,0)) := by
  refine ⟨fun hc ↦ stable_of_circular hl hc _,fun h ↦ of_response hl a ?_⟩
  simpa only [Prod.neg_mk,neg_zero,neg_neg,he] using stable_neg _ (stable_body E h)

theorem circular_iff_cell (hl : Hard dimension) (a : NativePublic.Index) (p : MapPos) :
    Circular ↔ Stable (fun i ↦ (cell i (p i) (a i),0)) :=
  circular_iff_column hl a _ (fun i ↦ column_sum i (p i) (a i))

attribute [local instance] NativeFlip.dim_ne

theorem circular_iff_first (hl : Hard dimension) :
    Circular ↔ Stable (fun i ↦ (cell i 0 (NativePublic.first i),0)) :=
  circular_iff_cell hl _ (fun _ ↦ 0)

end

/-! ## Equivalence between uniform hidden and fixed translations -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

variable (T : Finset (Fin (dimension k)))

local notation "Raw" => HelperEntropy.Observation k

variable (U : Finset (Fin (dimension k))) (w : Bits (dimension k))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark observe_blank)

open Tangent.Clique.Direct.Complement (real_score zero_score)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "O" => StoredParity.Circuit.View k

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeShift (shifted shifted_gates shift_ideal)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, SampleableType (I i)]

abbrev Actions (J : ℕ → Type) := ∀ i, J i → HelperEntropy.Observation i

def perturb (Z : Actions I) : ProbComp O := do
  let p ← $ᵗ (I k)
  let X ← realView
  return save (readRaw X + Z k p)

noncomputable def randomDist (Z : Actions I) (f : ViewObserver k) :=
  |score (perturb k Z) f - score realView f|

def Hidden (Z : Actions I) := ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i),
    Small f P → negligible (fun i ↦ ENNReal.ofReal (randomDist i Z (f i)))

theorem average (Z : Actions I) (f : ViewObserver k) :
    randomDist k Z f = |(𝔼 p, value k f (Z k p)) - value k f 0| := by
  rw [randomDist,value_zero]
  simp only [value,score,perturb,bind_assoc,LawfulMonad.pure_bind,
    BlockBinary.probOutput_bind_uniform_fintype_toReal,← Fintype.expect_eq_sum_div_card]
  rfl

theorem seen (Z : Actions I) (f : ViewObserver k) :
    ∃ p, randomDist k Z f ≤ dist k f (Z k p) := by
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ
    (fun p ↦ dist k f (Z k p)) Finset.univ_nonempty
  refine ⟨p,?_⟩
  rw [average]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const
    (ι := I k) Finset.univ_nonempty (value k f 0)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty hp)

theorem hide (Z : Actions I) (h : ∀ p : ∀ i, I i, Stable (fun i ↦ Z i (p i))) :
    Hidden Z := by
  intro P f hf
  choose p hp using fun i ↦ seen i Z (f i)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hp i)) (h p P f hf)

theorem step (Z : Actions I) (f : ViewObserver k) (z : Raw) :
    randomDist k Z (shifted k f z) =
      |NativeUnit.step (Z k) (value k f) z - value k f z| := by
  simp only [average,NativeUnit.step,compose,zero_add,add_comm z]

theorem bound (Z : Actions I) (f : ViewObserver k) (p : I k) :
    ∃ z, dist k f (Z k p)^4 ≤
      20 * (Fintype.card (I k):ℝ) * randomDist k Z (shifted k f z) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ randomDist k Z (shifted k f z)) Finset.univ_nonempty
  have h := NativeUnit.directed (Z k) (value k f) (range k f)
    (fun x ↦ (step k Z f x).symm.le.trans (hz x (Finset.mem_univ _))) p 0
  rw [zero_add] at h
  refine ⟨z,?_⟩
  rw [dist,Even.pow_abs (by decide : Even 4)]
  exact h

theorem reveal (Z : Actions I) (J : Polynomial ℕ) (hj : ∀ i, Fintype.card (I i) ≤ J.eval i)
    (h : Hidden Z) (p : ∀ i, I i) : Stable (fun i ↦ Z i (p i)) := by
  intro P f hf
  choose z hz using fun i ↦ bound i Z (f i) (p i)
  have ht : Small (fun i ↦ shifted i (f i) (z i)) (queryPoly P) :=
    fun i ↦ shifted_gates i P _ (hf i) _
  apply SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _)
  apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
  refine negligible_of_le ?_ (scaled (20*J) (h _ _ ht))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat,← pow_mul]
  refine (hz i).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hj i)) (by norm_num)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMirror
