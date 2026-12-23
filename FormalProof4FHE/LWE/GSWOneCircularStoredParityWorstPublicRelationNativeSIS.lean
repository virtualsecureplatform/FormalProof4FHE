import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSystem
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRedacted

/-! # Projecting all public rows to SIS at the native LWE dimension -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

def allRows : Fin pub ↪ Fin M where
  toFun := row
  inj' := fun _ _ h ↦ by
    have he := congrArg Fin.val h
    exact Fin.ext he

abbrev Seeds := Seed (modulus k) pub N
abbrev Output := Mat (modulus k) N N × V
abbrev Challenge := System.Coord k → V

def reduceRows (H : Seeds k) : Batch k →+ Output k where
  toFun X := (compressRows (compress (allRows k) H) X.1,compress (allRows k) H X.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

def assemble : Seeds k × Output k ≃ Challenge k where
  toFun x := Sum.elim (fun _ ↦ x.2.2) (Sum.elim (-x.2.1) (-x.1))
  invFun f := (fun j ↦ -f (.inr (.inr j)), Matrix.of fun i ↦ -f (.inr (.inl i)), f (.inl ()))
  left_inv x := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (Matrix.ext fun i j ↦ ?_) rfl)
    · exact neg_neg _
    · exact neg_neg _
  right_inv f := by
    funext i
    rcases i with _|(_|_)
    · rfl
    · exact neg_neg _
    · exact neg_neg _

def challenge (H : Seeds k) (X : Batch k) := assemble k (H,reduceRows k H X)

def onPublic (X : Batch k) := ∀ j : J, signedDigit k (Disclosure.Selective.Counts.entry k X j) ∧
  (j.2 ∉ Set.range (allRows k) → Disclosure.Selective.Counts.entry k X j = 0)

variable (H : Seeds k)

theorem lift_row (hh : Tensor.Difference.coversAll H) (y : V) :
    ∃ v : Body k, compress (allRows k) H v = y ∧
      ∀ j, signedDigit k (v j) ∧ (j ∉ Set.range (allRows k) → v j = 0) := by
  obtain ⟨a,b,rfl⟩ := hh y
  let pad := fun t : Fin (publicSamples k) → Bool ↦
    Function.extend (allRows k) (binaryEmbed t : Vec (modulus k) _) (0 : Body k)
  have hv (t) : compress (allRows k) H (pad t) = binarySubsetSum H t := by
    funext j
    simp [pad,compress,vecMul,dotProduct,Function.Injective.extend_apply (allRows k).injective,
      binaryEmbed,binarySubsetSum,Finset.sum_apply,ite_apply,ite_mul]
  refine ⟨pad a - pad b,by rw [map_sub,hv,hv],?_⟩
  intro j
  by_cases h : j ∈ Set.range (allRows k)
  · refine ⟨?_,fun hn ↦ (hn h).elim⟩
    obtain ⟨i,rfl⟩ := h
    simp only [Pi.sub_apply,pad,Function.Injective.extend_apply (allRows k).injective,binaryEmbed]
    split_ifs <;> simp [signedDigit]
  have hn : ¬∃ i, allRows k i = j := h
  simp [pad,Function.extend,hn,signedDigit]

theorem lift_all (hh : Tensor.Difference.coversAll H) (y : Output k) :
    ∃ X : Batch k, reduceRows k H X = y ∧ onPublic k X := by
  choose v hv hs using lift_row k H hh
  refine ⟨(Matrix.of fun i ↦ v (y.1 i),v y.2),Prod.ext ?_ (hv y.2),?_⟩
  · exact Matrix.ext fun i j ↦ congrFun (hv (y.1 i)) j
  rintro ⟨_|i,j⟩
  · exact hs _ j
  exact hs _ j
variable (B : Batch k)

theorem rotation_exact (hb : onPublic k B) (X : Batch k) (hx : ¬border k X) :
    rotate k B X = X + B := by
  have he (j : J) : Disclosure.Selective.Counts.entry k (rotate k B X) j = Disclosure.Selective.Counts.entry k X j + Disclosure.Selective.Counts.entry k B j := by
    rw [entry_rotate]
    exact no_carry k _ _ (hb j).1 (fun h ↦ hx ⟨j,false,h⟩) (fun h ↦ hx ⟨j,true,h⟩)
  exact Prod.ext (Matrix.ext fun i j ↦ he (some i,j)) (funext fun j ↦ he (none,j))

def redact (X : Batch k) (j : J) : R :=
  if j.2 ∈ Set.range (allRows k) then splice k (Disclosure.Selective.Counts.entry k X j) 0 else Disclosure.Selective.Counts.entry k X j

theorem rotate_redact (hb : onPublic k B) (X : Batch k) :
    redact k (rotate k B X) = redact k X := by
  funext j
  unfold redact
  rw [entry_rotate,cycleLow]
  split
  · exact splice_twice k _ _
  next h =>
    rw [(hb j).2 h,add_zero,splice,sub_add_cancel]
variable (H : Seeds k) (P : Output k → (Option (Fin (dimension k)) × Fin (count k) → ZMod (modulus k)) → Prop)

noncomputable def translated (u : Output k) :=
  expectation (key s) fun X ↦
    if P (reduceRows k H X + u) (redact k X) then (1:ℝ) else 0

noncomputable def independentMean :=
  expectation ($ᵗ Output k) fun y ↦ expectation (key s) fun X ↦
    if P y (redact k X) then (1:ℝ) else 0


theorem translate_bound (hh : Tensor.Difference.coversAll H) (u v : Output k) :
    translated k s H P u ≤ translated k s H P v + toll k := by
  obtain ⟨D,hd,hs⟩ := lift_all k H hh (v-u)
  refine (rotation_loss k s D (fun X ↦ P (reduceRows k H X + u) (redact k X))).trans ?_
  rw [toll,← add_assoc]
  refine add_le_add (le_trans ?_ (add_le_add le_rfl (border_bound k s))) le_rfl
  unfold translated
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  simp only [rotate_redact k D hs]
  by_cases hx : border k X
  · rw [ite_eq_left hx]
    split_ifs <;> norm_num
  rw [ite_eq_right hx,add_zero,rotation_exact k D hs X hx,map_add,hd,add_assoc,sub_add_cancel]

theorem mean_translated :
    expectation ($ᵗ Output k) (translated k s H P) = independentMean k s P := by
  unfold translated independentMean
  rw [swap ($ᵗ Output k),swap ($ᵗ Output k)]
  apply congrArg (expectation _)
  funext X
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun x : ℝ ↦ x / _) ?_
  exact Fintype.sum_equiv (Equiv.addLeft (reduceRows k H X)) _ _ fun _ ↦ rfl

theorem conditional_uniform (hh : Tensor.Difference.coversAll H) :
    |translated k s H P 0 - independentMean k s P| ≤ toll k := by
  rw [← mean_translated k s H P]
  have ha := expectation_const ($ᵗ Output k) (translated k s H P 0)
  have hb := expectation_const ($ᵗ Output k) (toll k)
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr ?_,sub_le_iff_le_add'.mpr ?_⟩
  · rw [← ha,← hb,← expectation_add]
    exact Span.mono_E _ (translate_bound k s H P hh 0)
  rw [← ha,← hb,← expectation_add]
  exact Span.mono_E _ fun y ↦ translate_bound k s H P hh y 0

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
