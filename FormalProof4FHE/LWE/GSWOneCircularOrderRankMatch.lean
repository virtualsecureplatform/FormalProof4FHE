import FormalProof4FHE.LWE.GSWOneCircularResponseLabelSecurity
import FormalProof4FHE.LWE.GSWOneCircularAdviceRankStored

/-! # Permutations of binary keys with one active row fixed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativeFixedBody (patch setBody)
open ResponseLabel (gap fixAt)
open RowSwap (active two_stages mix_same mix_zero)

/-! ## Permuting the positions of a binary input within a Hamming level -/

section

variable {n m q w : ℕ}
local notation "K" => Bits n

def level (s : K) : Fin (n+1) :=
  ⟨Fintype.card {i // s i = true},Nat.lt_succ_of_le
    ((Fintype.card_subtype_le (fun i ↦ s i = true)).trans_eq (Fintype.card_fin n))⟩

theorem match_level (s x : K) (hs : level s = level x) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, x (π i) = s i := by
  have he : Fintype.card {i // s i = true} = Fintype.card {i // x i = true} :=
    congrArg Fin.val hs
  let es := Equiv.sumCompl (fun i ↦ s i = true)
  let ex := Equiv.sumCompl (fun i ↦ x i = true)
  let f := Fintype.equivOfCardEq he
  have hc : Fintype.card {i // ¬ s i = true} = Fintype.card {i // ¬ x i = true} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,he]
  let g := Fintype.equivOfCardEq hc
  refine ⟨es.symm.trans ((Equiv.sumCongr f g).trans ex),?_⟩
  intro i
  obtain ⟨a,rfl⟩ := es.surjective i
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  cases a with
  | inl a => exact (f a).property.trans a.property.symm
  | inr a =>
    exact (Bool.eq_false_iff.mpr (g a).property).trans (Bool.eq_false_iff.mpr a.property).symm

/-- The total cost of a bound proved on one level at a time. -/
theorem combine_levels {I : Type} [Fintype I] [Nonempty I]
    {L : Type} [Fintype L] [DecidableEq L] (w : I → L) (f : I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ s, (𝔼 x, if w s = w x then f s else 0) ≤ δ) :
    (𝔼 s, f s) ≤ (Fintype.card L : ℝ) * δ := by
  have hb (l : L) : (𝔼 s, if l = w s then f s else 0) ≤ δ := by
    by_cases hl : ∃ s, l = w s
    · obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter (fun s ↦ l = w s)) f
        (by obtain ⟨s,hs⟩ := hl; exact ⟨s,by simp [hs]⟩)
      have he := (Finset.mem_filter.mp hs).2
      refine le_trans (Finset.expect_le_expect ?_) (h s)
      intro x _
      rw [← he]
      split
      · exact hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by assumption⟩)
      exact le_rfl
    simp [not_exists.mp hl,hδ]
  have he (s : I) : f s = ∑ l, if l = w s then f s else 0 := by simp
  conv_lhs =>
    arg 2
    ext s
    rw [he]
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ hb l)

end

/-! ## A separate reordering in each column -/

section

variable {n m q w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable (π : Fin m → Equiv.Perm (Fin n))

def rows : Matrix (Fin n) (Fin m) (ZMod q) ≃ Matrix (Fin n) (Fin m) (ZMod q) where
  toFun A := fun i j ↦ A (π j i) j
  invFun A := fun i j ↦ A ((π j).symm i) j
  left_inv A := Matrix.ext fun i j ↦ congrArg (fun a ↦ A a j) ((π j).apply_symm_apply i)
  right_inv A := Matrix.ext fun i j ↦ congrArg (fun a ↦ A a j) ((π j).symm_apply_apply i)

def reroute : (Raw) ≃ (Raw) := Equiv.prodCongr (rows π) (Equiv.refl _)

theorem phase (s x : K) (h : ∀ j i, x (π j i) = s i) (A : Mask) :
    binaryEmbed s ᵥ* rows π A = binaryEmbed x ᵥ* A := by
  funext j
  exact Fintype.sum_equiv (π j) _ _ fun i ↦ by simp only [binaryEmbed,h]; rfl

theorem fixed [NeZero q] (χ : ProbComp Q) (s x : K) (h : ∀ j i, x (π j i) = s i)
    (v : Body) (F : Test) :
    run χ x (0,v) (F ∘ reroute π) = run χ s (0,v) F := by
  simp only [score,run,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (rows π) _ _ fun A ↦ ?_
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  simp only [phase π s x h,Prod.mk_add_mk,add_zero]
  rfl

theorem independent [NeZero q] (F : Test) :
    score ($ᵗ Raw) (F ∘ reroute π) = score ($ᵗ Raw) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (reroute π) _ _ fun _ ↦ rfl

theorem signals :
    pull (reroute π) (batch q n m w) ⊆ batch q n m w := by
  rintro _ ⟨_,⟨⟨_|i,j,a⟩,rfl⟩,rfl⟩
  · exact ⟨(none,j,a),rfl⟩
  exact ⟨(some (π j i),j,a),rfl⟩

end

/-! ## Aligning a Hamming level while keeping one row fixed -/

section

variable {n m q w : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin n
local notation "Body" => Fin m → ZMod q

theorem pin (s x : K) (p : Pos) (h : level s = level x) (hp : s p = x p) :
    ∃ π : Equiv.Perm (Fin n), π p = p ∧ ∀ i, x (π i) = s i := by
  obtain ⟨π,hπ⟩ := match_level s x h
  refine ⟨π.trans (Equiv.swap (π p) p),Equiv.swap_apply_left _ _,?_⟩
  intro i
  rw [Equiv.trans_apply]
  by_cases h₁ : π i = π p
  · rw [h₁,Equiv.swap_apply_left,hp.symm,π.injective h₁]
  by_cases h₂ : π i = p
  · rw [h₂,Equiv.swap_apply_right,hπ,hp,← h₂,hπ]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,hπ]

end

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Pos" => Fin (dimension k)
local notation "frozen" p:arg v:arg D:arg => NativeFixedBody.test k p v v D
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

noncomputable def anchor (s : Ks) : Pos :=
  if h : ∃ p, s p = true then Classical.choose h else ⟨0,by rw [dim_formula]; positivity⟩

noncomputable def label (s : Ks) : Fin (N+1) × Fin N := (level s,anchor k s)

theorem anchor_active (s : Ks) (hs : ∃ p, s p = true) : s (anchor k s) = true := by
  rw [anchor,dite_eq_left hs]
  exact Classical.choose_spec hs

theorem same_level (s x : Ks) (h : label k s = label k x) :
    s (anchor k s) = x (anchor k s) := by
  obtain ⟨hw,hp⟩ := Prod.mk.inj h
  have he : Fintype.card {i // s i = true} = Fintype.card {i // x i = true} :=
    congrArg Fin.val hw
  by_cases hs : ∃ p, s p = true
  · obtain ⟨i,hi⟩ := hs
    have hx : 0 < Fintype.card {i // x i = true} := by
      rw [← he]
      exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    obtain ⟨⟨j,hj⟩⟩ := Fintype.card_pos_iff.mp hx
    rw [anchor_active k s ⟨i,hi⟩,hp,anchor_active k x ⟨j,hj⟩]
  have hx : ¬∃ p, x p = true := by
    rintro ⟨i,hi⟩
    have hz : 0 < Fintype.card {i // s i = true} := by
      rw [he]
      exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
    obtain ⟨⟨j,hj⟩⟩ := Fintype.card_pos_iff.mp hz
    exact hs ⟨j,hj⟩
  exact (Bool.eq_false_iff.mpr (not_exists.mp hs _)).trans
    (Bool.eq_false_iff.mpr (not_exists.mp hx _)).symm

theorem frozen_gap (s : Ks) (D : offer) (v : Body) :
    gap k s (fixAt k s v D) = gap k s (frozen (anchor k s) v D) := by
  by_cases hs : ∃ p, s p = true
  · rw [fixAt,dite_eq_left hs,anchor,dite_eq_left hs]
  have he : s = blank k := funext fun i ↦ Bool.eq_false_iff.mpr (not_exists.mp hs i)
  have hz : jointMessages (p := pub) g s = 0 := by
    rw [he]
    funext j
    unfold errorCount at j
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;>
      simp [jointMessages,selfKeyMessages,binaryEmbed,blank] <;> rfl
  have hm : mark s = 0 := by
    rw [stamp,hz]
    apply Prod.ext
    · ext i j; simp [maskShift]
    ext j; simp [bodyShift]
  simp only [gap,hm,sub_self]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderRank
