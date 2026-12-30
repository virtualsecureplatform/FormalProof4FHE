import FormalProof4FHE.LWE.GSWOneCircularWalshSampleBound
import Mathlib.Combinatorics.SetFamily.Shatter

/-! # Adaptive thresholds and finite VC dimension on the mask inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshShatter
open Matrix Finset
open Prediction (Bits)
open NativeDiagonal (energy)
open WalshSample (patterns tests Few)

/-! ## The number of patterns of a class of bounded VC dimension -/

section
variable {X I : Type} [Fintype I]
variable (F : I → X → Bool)

/-- The largest finite set allowing every labelling has size at most d. -/
def Dimension (d : ℕ) : Prop :=
  ∀ S : Finset X, (∀ y : X → Bool, ∃ i, ∀ x ∈ S, F i x = y x) → S.card ≤ d

noncomputable def positives (A : Finset X) (r : A → Bool) := univ.filter fun x ↦ r x = true

noncomputable def restricted (A : Finset X) := (patterns F A).image (positives A)

theorem injective (A : Finset X) : Function.Injective (positives A) := by
  intro f g he
  funext x
  have hh : x ∈ positives A f ↔ x ∈ positives A g := by rw [he]
  simpa [positives] using hh

theorem member {Z : Type} {G : I → X → Z} {A : Finset X} {r : A → Z}
    (h : r ∈ patterns G A) : ∃ i, (fun x : A ↦ G i x) = r := by
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact ⟨i,hi⟩

theorem sample_dimension {d : ℕ} (h : Dimension F d) (A : Finset X) :
    (restricted F A).vcDim ≤ d := by
  refine Finset.sup_le_iff.mpr fun S hs ↦ ?_
  have hS := mem_shatterer.mp hs
  rw [← card_image_of_injective S (Subtype.val_injective (p := fun x ↦ x ∈ A))]
  refine h _ fun y ↦ ?_
  obtain ⟨T,ht,he⟩ := hS (show S.filter (fun x ↦ y x.val = true) ⊆ S from filter_subset _ _)
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
  obtain ⟨i,rfl⟩ := member hr
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have h₁ : z ∈ S ∩ positives A (fun a ↦ F i a.val) ↔
      z ∈ S.filter (fun x ↦ y x.val = true) := by rw [he]
  simpa [positives,hz] using h₁

theorem growth {d a : ℕ} (h : Dimension F d) (A : Finset X) (ha : A.card ≤ 2^a) :
    (patterns F A).card ≤ 2^((a+1)*d) := by
  let C := restricted F A
  have hd : C.vcDim ≤ d := sample_dimension F h A
  have eq : (patterns F A).card = C.card :=
    (card_image_of_injective _ (injective A)).symm
  rw [eq]
  refine (card_le_card_shatterer C).trans (card_shatterer_le_sum_vcDim.trans ?_)
  have he (i : ℕ) (hi : i ∈ Iic C.vcDim) : (Fintype.card A).choose i ≤ (2^a)^d := by
    rw [Fintype.card_coe]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left ha i).trans
      (Nat.pow_le_pow_right (by positivity) ((mem_Iic.mp hi).trans hd)))
  refine (sum_le_sum he).trans ?_
  rw [sum_const,smul_eq_mul,Nat.card_Iic,add_mul a 1 d,one_mul,pow_add,← pow_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ hd).trans (Nat.lt_two_pow_self (n := d)))

end

/-! ## Thresholds of real inner products with unrestricted coefficients -/

section

variable {X I : Type} {F : I → X → Bool} {d : ℕ}

/-- The weights may change with i. The coordinates tested are fixed over i. -/
def Threshold (F : I → X → Bool) (d : ℕ) : Prop :=
  ∃ (a : I → Fin d → ℝ) (b : X → Fin d → ℝ),
    ∀ i x, F i x = true ↔ 0 ≤ a i ⬝ᵥ b x

theorem nonnegative (a : I → Fin d → ℝ) (b : X → Fin d → ℝ)
    (h : ∀ i x, F i x = true ↔ 0 ≤ a i ⬝ᵥ b x) (S : Finset X)
    (hs : ∀ y : X → Bool, ∃ i, ∀ x ∈ S, F i x = y x)
    (g : S → ℝ) (hg : ∑ x : S, g x • b x.val = 0) (z : S) : 0 ≤ g z := by
  let y (x : X) := if hx : x ∈ S then decide (0 ≤ g ⟨x,hx⟩) else false
  obtain ⟨i,hi⟩ := hs y
  have hh (x : S) : 0 ≤ a i ⬝ᵥ b x.val ↔ 0 ≤ g x := by
    rw [← h,hi x.val x.property]
    simp [y,x.property]
  have he : ∑ x : S, g x * (a i ⬝ᵥ b x.val) = 0 := by
    have hx := congrArg (fun v ↦ a i ⬝ᵥ v) hg
    simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using hx
  have hp (x : S) (_ : x ∈ univ) : 0 ≤ g x * (a i ⬝ᵥ b x.val) := by
    rcases le_or_gt 0 (g x) with hr|hr
    · exact mul_nonneg hr ((hh x).mpr hr)
    exact mul_nonneg_of_nonpos_of_nonpos hr.le (not_le.mp (mt (hh x).mp hr.not_ge)).le
  have hz := (sum_eq_zero_iff_of_nonneg hp).mp he z (mem_univ z)
  by_contra! hn
  exact (mul_pos_of_neg_of_neg hn (not_le.mp (mt (hh z).mp hn.not_ge))).ne' hz

theorem threshold (hf : Threshold F d) : Dimension F d := by
  obtain ⟨a,b,h⟩ := hf
  intro S hs
  have hi : LinearIndependent ℝ (fun x : S ↦ b x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg z
    have h₁ := nonnegative a b h S hs g hg z
    have h₂ := nonnegative a b h S hs (-g) (by
      simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,hg,neg_zero]) z
    rw [Pi.neg_apply] at h₂
    linarith
  simpa only [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] using hi.fintype_card_le_finrank

end

/-! ## Composition with adaptive decisions -/

section
variable {X I Y Z : Type} [Fintype I]

/-- An initial label of b bits and a dimension budget d. -/
def Count (F : I → X → Y) (b d : ℕ) :=
  ∀ (A : Finset X) (a : ℕ), A.card ≤ 2^a → (patterns F A).card ≤ 2^(b + (a+1)*d)

theorem single {F : I → X → Bool} {d : ℕ} (hf : Dimension F d) : Count F 0 d := by
  intro A a ha
  rw [zero_add]
  exact growth F hf _ ha

theorem label [Fintype Y] (F : I → Y) {b : ℕ} (hy : Fintype.card Y ≤ 2^b) :
    Count (fun i (_ : X) ↦ F i) b 0 := by
  intro A a _
  rw [mul_zero,add_zero]
  refine le_trans (b := (univ.image (fun y : Y ↦ fun _ : A ↦ y)).card) ?_
    (card_image_le.trans (by rwa [card_univ]))
  apply card_le_card
  intro r hr
  obtain ⟨i,rfl⟩ := member hr
  exact mem_image.mpr ⟨F i,mem_univ _,rfl⟩

theorem local_map {F : I → X → Y} {b d : ℕ} (hf : Count F b d) (G : X → Y → Z) :
    Count (fun i x ↦ G x (F i x)) b d := by
  intro A a ha
  refine le_trans (b := ((patterns F A).image
    (fun r ↦ fun x : A ↦ G x (r x))).card) ?_ (card_image_le.trans (hf A a ha))
  apply card_le_card
  intro r hr
  obtain ⟨i,rfl⟩ := member hr
  exact mem_image.mpr ⟨fun x ↦ F i x,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩

theorem step {F : I → X → Y} {G : I → X × Y → Z} {b c d e : ℕ}
    (hf : Count F b d) (hg : Count G c e) :
    Count (fun i x ↦ G i (x,F i x)) (b+c) (d+e) := by
  intro A a ha
  let point (r : A → Y) (x : A) := (x.val,r x)
  let B (r : A → Y) := univ.image (point r)
  let index (r : A → Y) (x : A) : B r := ⟨point r x,mem_image_of_mem _ (mem_univ x)⟩
  let C (r : A → Y) := (patterns G (B r)).image (fun z ↦ z ∘ index r)
  have hc (r : A → Y) : (C r).card ≤ 2^(c+(a+1)*e) := by
    refine card_image_le.trans (hg _ a (card_image_le.trans ?_))
    rwa [card_univ,Fintype.card_coe]
  have hin : patterns (fun i x ↦ G i (x,F i x)) A ⊆ (patterns F A).biUnion C := by
    intro v hv
    obtain ⟨i,rfl⟩ := member hv
    let r := fun x : A ↦ F i x
    have hr : r ∈ patterns F A := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr
      ⟨fun x ↦ G i x,mem_image.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩⟩
  refine (card_le_card hin).trans (card_biUnion_le.trans ((sum_le_sum fun r _ ↦ hc r).trans ?_))
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (hf A a ha)).trans ?_
  rw [← pow_add,show b+(a+1)*d+(c+(a+1)*e) = b+c+(a+1)*(d+e) by ring]

theorem ask {F : I → X → Y} {G : I → X × Y → Bool} {b d e : ℕ}
    (hf : Count F b d) (hg : Dimension G e) :
    Count (fun i x ↦ (F i x,G i (x,F i x))) b (d+e) := by
  have h := step hf (local_map (single hg) (fun z u ↦ (z.2,u)))
  rwa [add_zero] at h

theorem compare {F : I → X → Y} {G : I → X × Y → Bool} {b d e : ℕ}
    (hf : Count F b d) (hg : Threshold G e) :
    Count (fun i x ↦ (F i x,G i (x,F i x))) b (d+e) :=
  ask hf (threshold hg)

def Fits (n h b d : ℕ) := b + (Nat.log 2 n+h+4)*d + 2*(h+1) ≤ n

theorem few {n : ℕ} {F : I → Bits n → Y} {h b d : ℕ}
    (hf : Count F b d) (hr : Fits n h b d) : Few F h := by
  refine ⟨_,hr,?_⟩
  intro A ha
  rw [show Nat.log 2 n+h+4 = (h+1+(Nat.log 2 n+2))+1 by omega]
  refine hf _ _ (ha.trans ?_)
  rw [tests,pow_add 2 (h+1)]
  refine Nat.mul_le_mul_left _ ?_
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [show Nat.log 2 n+2 = Nat.log 2 n+1+1 by omega,pow_succ]
  omega

theorem bound {n : ℕ} {F : I → Bits n → ℝ} {h b d : ℕ}
    (hf : Count F b d) (hr : Fits n h b d) (hu : ∀ i x, F i x ∈ Set.Icc (0:ℝ) 1)
    (g : Bits n → I) : energy (F ∘ g) ≤ (2:ℝ)^(n-2*h) :=
  WalshSample.limit hu (few hf hr) g

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshShatter
