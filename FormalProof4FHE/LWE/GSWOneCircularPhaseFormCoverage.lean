import FormalProof4FHE.LWE.GSWOneCircularPhaseFormSecurity
import FormalProof4FHE.LWE.GSWOneCircularAffineSupportAverage

/-! # Applicability to the original pair coefficients -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseForm
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows)
open PrecisionGates (twoWidths)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne raw headRow)
open CoveredHint (Few)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## The symmetric entries in the actual GSW matrix units -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "C" => Triangle.Index d
local notation "P" => ZMod p
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Box" => Fin (d.choose 2) → Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "Pos" => Fin (d+1)
local notation "Cells" => Finset (Fin d)
open CoveredHint (inside exterior)

def internal (U : Cells) (c : C) :=
  inside U (Half.pair c).1.succ && inside U (Half.pair c).2.succ

def full (a : ℕ) : Box :=
  fun c ↦ ((2 : P)^a) • VectorOnly.unit (p := p) (fun _ ↦ false) c

omit [NeZero p] in
theorem at_entry (a : ℕ) (c : C) (i j : Pos) :
    full (d := d) (p := p) a c i j =
      if i = (Half.pair c).1.succ ∧ j = (Half.pair c).2.succ then (2:P)^a else 0 := by
  simp [full,VectorOnly.unit,Oriented.other,Oriented.owner]

omit [NeZero p] in
theorem outside (a : ℕ) (U : Cells) (c : C) (hc : internal U c = false) :
    Cancels U (full (p := p) a c) := by
  have hz (i j : Pos) (hi : inside U i = true) (hj : inside U j = true) :
      full (p := p) a c i j = 0 := by
    rw [at_entry]
    apply ite_eq_right
    rintro ⟨rfl,rfl⟩
    simp [internal,hi,hj] at hc
  exact fun i j hi hj _ ↦ by rw [hz _ _ hi hj,hz _ _ hj hi,add_zero]

omit [NeZero p] in
theorem unit_iff {a : ℕ} (ha : (2:P)^a ≠ 0) (U : Cells) (s : Bits d) (c : C) :
    LinearOn U s (full (p := p) a c) ↔ internal U c = false := by
  rw [iff_cancels]
  refine ⟨fun h ↦ ?_,outside a U c⟩
  cases hm : internal U c
  · rfl
  have hae := (Bool.and_eq_true _ _).mp hm
  have hn := (ChoiceTable.pair_lt c).ne
  have hh := h _ _ hae.1 hae.2 (fun he ↦ hn (Fin.succ_injective _ he))
  simp [at_entry,hn.symm,ha] at hh

omit [NeZero p] in
theorem encode (a : ℕ) (s : Bits d) (f : Body) (G : Mask) (T : Box) :
    draw s (form s (full a)) f G T =
      VectorOnly.response a (fun _ ↦ false) s f G T true := by
  unfold draw VectorOnly.response
  refine congrArg (VectorOnly.read f G) ?_
  funext c
  simp only [VectorOnly.matrix,ite_true,sub_mulVec,Pi.sub_apply,raw,form,full]

omit [NeZero p] in
theorem values (a : ℕ) (s : Bits d) (i j : I) (h : i < j) :
    phase (p := p) s (form s (full a)) (Triangle.rank i j h) =
      (2:P)^a * ((bits s) i * (bits s) j) := by
  simp only [phase,form,dotProduct,mulVec,at_entry,Half.pair_rank]
  simp only [ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_ite,mul_zero,AnchoredHint.tail]
  ring

end

/-! ## How many secrets can have all pair phases approximately affine -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "C" => Triangle.Index d
local notation "P" => ZMod p
local notation "vec" => Fin (d.choose 2) → Fin (d+1) → ZMod p
open CoveredHint (inside exterior)

open NativeXor (Fits val)

def closeAt (a B : ℕ) (Z : vec) (s : Bits d) :=
  ∀ c, ∃ e : ℤ, |e| ≤ B ∧ phase s (form s (full (p := p) a)) c = phase s Z c + e

omit [NeZero p] in
theorem affine (Z : vec) (c : C) (S : Finset (Bits d)) :
    Fits (· ∈ S) (fun s ↦ phase s Z c) := by
  refine ⟨tail Z c,head Z c,fun s _ ↦ ?_⟩
  dsimp only
  rw [split,Pi.add_apply,add_comm]
  rfl

omit [NeZero p] in
theorem represents_pair {S : Finset (Bits d)} {Z : vec} {a B : ℕ}
    (hs : ∀ s ∈ S, closeAt a B Z s) (i j : I) (h : i < j) :
    ∃ (f : Bits d → P) (e : Bits d → ℤ), Fits (· ∈ S) f ∧
      ∀ s ∈ S, |e s| ≤ B ∧ ((↑(2^a : ℕ) : P) * (val (s i)*val (s j))) = f s + e s := by
  let c := Triangle.rank i j h
  have he (s : Bits d) : ∃ e : ℤ, s ∈ S →
      |e| ≤ B ∧ phase s (form s (full (p := p) a)) c = phase s Z c + e := by
    by_cases h₁ : s ∈ S
    · obtain ⟨e,he⟩ := hs s h₁ c
      exact ⟨e,fun _ ↦ he⟩
    exact ⟨0,fun h₂ ↦ False.elim (h₁ h₂)⟩
  choose e he using he
  refine ⟨_,e,affine Z c S,fun s h₁ ↦ ⟨(he s h₁).1,?_⟩⟩
  rw [← (he s h₁).2,Nat.cast_pow,Nat.cast_ofNat]
  exact (values a s i j h).symm

omit [NeZero p] in
theorem models {S : Finset (Bits d)} {Z : vec} {a B : ℕ} (hs : ∀ s ∈ S, closeAt a B Z s) :
    AffineSupport.Models p (2^a) B S := by
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact represents_pair hs i j h
  · subst j
    refine ⟨fun s ↦ (2:P)^a * val (s i),fun _ ↦ 0,(NativeXor.bit i).mul _,?_⟩
    intro s _
    cases hi : s i <;> simp [val,hi]
  obtain ⟨f,e,hf,he⟩ := represents_pair hs j i h
  refine ⟨f,e,hf,fun s ht ↦ ?_⟩
  simpa only [mul_comm (val (s j)) (val (s i))] using he s ht

omit [NeZero p] in
theorem support {a B : ℕ} (h : AffineSupport.Separate p (2^a) B (AffineSupport.limit d))
    (Z : vec) : (Finset.univ.filter (closeAt a B Z)).card < AffineSupport.limit d :=
  AffineSupport.support h (models (Z := Z) (fun _ hs ↦ (Finset.mem_filter.mp hs).2))

end

/-! ## Counting the successes of a list chosen from the exterior -/

section

variable {d h j m : ℕ} {Y : Type}
local notation "Ks" => Bits d
local notation "cells" => Bits d → Finset (Fin d)

theorem list_count (P : Ks → Y → Prop) (hs : ∀ z, (Finset.univ.filter (fun t ↦ P t z)).card ≤ m)
    (U : cells) (W : Ks → Y) (hw : Few U W j)
    (s : Ks) (x : Bits h → Ks) (hx : Function.Injective x)
    (ha : ∀ a, Apart (U s) s (x a)) :
    (Finset.univ.filter (fun a ↦ P (x a) (W (x a)))).card ≤ j*m := by
  obtain ⟨A,hA,hh⟩ := hw s
  let S := fun u ↦ Finset.univ.filter fun t ↦ P t (W u)
  refine le_trans (b := (A.biUnion S).card)
    (Finset.card_le_card_of_injOn x ?_ hx.injOn) (Finset.card_biUnion_le.trans ?_)
  · intro a h
    obtain ⟨u,hu,he⟩ := hh _ (ha a)
    refine Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [← he]
    exact (Finset.mem_filter.mp h).2
  refine le_trans (Finset.sum_le_sum (fun u _ ↦ hs (W u))) ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hA

theorem frequency (P : Ks → Y → Prop) (hs : ∀ z, (Finset.univ.filter (fun t ↦ P t z)).card ≤ m)
    (U : cells) (hu : Consistent U) (ht : ∀ s, h ≤ (U s).card)
    (W : Ks → Y) (hw : Few U W j) :
    (𝔼 s, if P s (W s) then (1:ℝ) else 0) ≤ ((j*m:ℕ):ℝ) * (1/2:ℝ)^h := by
  rw [NativeBlock.cell_mean U hu]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  rw [NativeBlock.average_cell (ht s) s (fun t ↦ if P t (W t) then (1:ℝ) else 0)]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  let e := Restriction.join (Interaction.layout (ht s)) Bool
  let x := fun a ↦ e (a,NativeBlock.exterior (ht s) s b)
  have hx : Function.Injective x := fun _ _ h ↦ congrArg Prod.fst (e.injective h)
  have hc := list_count P hs U W hw s x hx (fun a ↦ NativeBlock.cell_kept (ht s) s a b)
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_boole,div_pow,one_pow,mul_one_div,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end

/-! ## Even approximate affine lists cover a negligible fraction at the actual scale -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open AffineSupport (limit cap cap_le Separate)

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "d" => dimension (atRoot k)
local notation "shift" => width (atRoot k) - 2 * scale k
local notation "Ks" => Bits (dimension (atRoot k))
local notation "cells" => Bits (dimension (atRoot k)) → Finset (Fin (dimension (atRoot k)))
local notation "Vec" => Fin (Nat.choose (dimension (atRoot k)) 2) →
  Fin (dimension (atRoot k)+1) → ZMod (modulus (atRoot k))

local notation "mag" => 2^(width (atRoot k)-2*scale k)
local notation "allowance" => 2^(atRoot k)

theorem separation :
    ∀ᶠ i in atTop, Separate (modulus (atRoot i)) (2^(width (atRoot i) - 2*scale i))
      (2^(atRoot i)) (limit (dimension (atRoot i))) := by
  filter_upwards [smaller,Mini.Remix.grows.eventually (eventually_polynomial_lt (2*AffineSupport.cap+1))]
    with i hi hl
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat] at hl
  have le := cap_le (atRoot i)
  have hh := (NativeTriangle.bits_fit i hi).1
  have hr : atRoot i ≤ scale i := hi.trans (Nat.le_succ _)
  constructor
  · have hx : 2 * limit (dimension (atRoot i)) < 2^(atRoot i) := by omega
    refine (Nat.mul_lt_mul_of_pos_right hx (show 0 < 2^(atRoot i) by positivity)).trans_le ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : limit (dimension (atRoot i)) + 1 ≤ 2^(atRoot i) := by omega
  refine (Nat.mul_le_mul_right _ hx).trans ?_
  rw [← pow_add,show modulus (atRoot i) = 2^width (atRoot i) by unfold modulus; rfl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def coverage (W : Ks → Vec) :=
  𝔼 s, if closeAt shift allowance (W s) s then (1:ℝ) else 0

theorem low {J : ℕ} (hs : Separate (modulus idx) mag allowance (limit d))
    (U : cells) (hu : Consistent U) (ht : ∀ s, twoWidths idx ≤ (U s).card)
    (W : Ks → Vec) (hw : Few U W J) :
    coverage k W ≤ ((J * cap.eval idx : ℕ) : ℝ) * (1/2:ℝ)^idx := by
  have hx : idx ≤ twoWidths idx := by unfold twoWidths; nlinarith
  exact frequency (fun s Z ↦ closeAt shift allowance Z s)
    (fun Z ↦ (support hs Z).le.trans (cap_le _)) U hu (fun s ↦ hx.trans (ht s)) W hw

end

section

local notation "idx" i:arg => atRoot i
local notation "Ks" i:arg => Bits (dimension (atRoot i))
local notation "cells" i:arg =>
  Bits (dimension (atRoot i)) → Finset (Fin (dimension (atRoot i)))
local notation "Vec" i:arg => Fin (Nat.choose (dimension (atRoot i)) 2) →
  Fin (dimension (atRoot i)+1) → ZMod (modulus (atRoot i))

theorem negligible_coverage (J : Polynomial ℕ) (U : ∀ i, cells i)
    (W : ∀ i, (Ks i) → (Vec i)) (hu : ∀ᶠ i in atTop, Consistent (U i))
    (ht : ∀ᶠ i in atTop, ∀ s, twoWidths (idx i) ≤ (U i s).card)
    (hw : ∀ᶠ i in atTop, Few (U i) (W i) (J.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (coverage i (W i))) := by
  have he := index_negligible (scaled (NativeTable.rescale J * AffineSupport.cap)
    DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [separation,hu,ht,hw] with i hs h₁ h₂ h₃
  apply ENNReal.ofReal_le_ofReal
  refine (low i hs (U i) h₁ h₂ (W i) h₃).trans ?_
  rw [Polynomial.eval_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (NativeTable.rescale_bound i J))) (by positivity)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseForm
