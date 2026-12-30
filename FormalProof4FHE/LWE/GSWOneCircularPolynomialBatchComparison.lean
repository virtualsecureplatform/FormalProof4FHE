import FormalProof4FHE.LWE.GSWOneCircularMaskCharacterResponses
import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureFilter

/-! # Security of translated LWE batches for binary polynomial tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PolynomialBatch
open Finset

open MajorityBasis (Degree bits)
open MajorityAgreement (sign)
open MajorityTransfer (Fits)
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Extrapolate (score)
open NativePublic (run)
open NativeParity (offset offset_run)
open MaskCharacter (mean rows)
open BoundedMoment (expectation)

/-! ## From the sign of a binary polynomial to acceptance probability -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "K" => ZMod 2
local notation "Secret" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Test" => BatchTranscript (ZMod q) n a → ProbComp Bool

def field (b : Bool) : K := if b then 1 else 0

def Reads (d : ℕ) (D : Raw → Bool) : Prop :=
  Degree (rows q n a) d (field ∘ D)

def observer (D : Raw → Bool) : Test := fun X ↦ pure (D X)

theorem prob (D : Raw → Bool) (X : Raw) :
    Pr[= true | observer D X].toReal = (1 - sign (field (D X)))/2 := by
  rw [observer,probOutput_pure]
  cases D X <;> norm_num [MajorityAgreement.sign,field]

variable [NeZero q]

noncomputable def accept (s : Secret) (v : Body) (D : Raw → Bool) : ℝ :=
  𝔼 A : Mask, Pr[= true | observer D (A,binaryEmbed s ᵥ* A + v)].toReal

theorem accept_eq (s : Secret) (v : Body) (D : Raw → Bool) :
    accept s v D = (1 - mean s v (field ∘ D))/2 := by
  simp only [accept,prob,MaskCharacter.mean,Function.comp_apply,div_eq_mul_inv,
    ← expect_mul,expect_sub_distrib,expect_const univ_nonempty]

theorem run_eq (χ : ProbComp R) (s : Secret) (u : Body) (D : Raw → Bool) :
    run χ s (0,u) (observer D) =
      expectation (ProbComp.sampleIID a χ) fun v ↦ accept s (v + u) D := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,accept,
    HelperEntropy.exchange,Prod.mk_add_mk,add_zero,add_assoc]

end

/-! ## Absorbing the low bits in the fresh interval noise -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "Secret" => Bits n
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n
variable [NeZero q] {w L : ℕ}

theorem high (hq : q = 2^w) (hL : 2*m+1 ≤ L) (e : Sel)
    (s : Secret) (hs : ∀ b, s (e b) = true) (hd : Fits d m) {D : Raw → Bool} (hD : Reads d D)
    (χ : ProbComp R) (z : Body) :
    |run χ s (0,(2:R)^L • z) (observer D) - run χ s 0 (observer D)| ≤
      (a:ℝ)*q*MajorityTransfer.factor m ^ t := by
  rw [show (0:Raw) = (0,0) from rfl,run_eq,run_eq]
  refine NativeBias.iid_average _ _ _ fun v _ ↦ ?_
  rw [add_zero,accept_eq,accept_eq,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  convert MaskCharacter.change_all hq hL e s hs v hD hd z using 1
  ring

noncomputable def cost (q a m t L r l : ℕ) :=
  Reduction.loss a r l (2^L) + (a:ℝ)*q*MajorityTransfer.factor m ^ t

theorem cost_nonneg (q a m t L r l : ℕ) : 0 ≤ cost q a m t L r l := by
  have h := CharacterShift.factor_nonneg m
  unfold cost Reduction.loss
  positivity

variable (r l : ℕ)
local notation "µ" => UniformInterval.sample q r l

theorem fixed (hq : q = 2^w) (hL : 2*m+1 ≤ L) (e : Sel)
    (s : Secret) (hs : ∀ b, s (e b) = true) (hd : Fits d m) {D : Raw → Bool} (hD : Reads d D)
    (Z : Raw) :
    |run µ s Z (observer D) - run µ s 0 (observer D)| ≤ cost q a m t L r l := by
  obtain ⟨z,v,hv,hl⟩ := NativeMeasure.split_vector (2^L) ((2:ℤ)^L)
    (by positivity) (by simp) (offset s Z)
  simp only [Int.cast_pow,Int.cast_ofNat] at hv
  have he : ((0,offset s Z) : Raw) = (0,v) + ((0,(2:R)^L • z) : Raw) := by
    rw [hv,Prod.mk_add_mk,zero_add,add_comm v]
  rw [offset_run µ s Z,he]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (NativeMeasure.noise r l (2^L) s _ _ v hl) (high hq hL e s hs hd hD µ z))

end

/-! ## An average over a shared pool of active binary coordinates -/

section
variable {n a m t d q : ℕ}
local notation "Secret" => Bits n
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Ix" => Fin t × Fin (2*m+1)
local notation "Sel" => (Fin t × Fin (2*m+1)) ↪ Fin n

theorem average {b : ℕ} (hb : t*(2*m+1)*b ≤ n) (f : Secret → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ s, f s ≤ 1)
    (hg : ∀ s, ∀ e : Sel, (∀ i, s (e i) = true) → f s ≤ δ) :
    (𝔼 s, f s) ≤ δ + ((t*(2*m+1):ℕ):ℝ)*(1/2:ℝ)^b := by
  let u := t*(2*m+1)
  let j : (Ix) ≃ Fin u := Fintype.equivFinOfCardEq (by simp [u])
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin u × Fin b) (β := Fin n) (by simpa [u] using hb)
  let P := fun _ : Fin 1 ↦ p
  have he : (𝔼 s, (δ + NativeParity.penalty P s)) = δ + (u:ℝ)*(1/2:ℝ)^b := by
    rw [expect_add_distrib,expect_const univ_nonempty,NativeParity.mean_penalty]
    norm_num
  refine le_trans ?_ he.le
  refine expect_le_expect fun s _ ↦ ?_
  by_cases h : NativeParity.penalty P s < 1
  · obtain ⟨x,hx⟩ := NativeParity.penalty_ready P s h 0
    exact (hg s (j.toEmbedding.trans (NativeParity.selectRow p x)) (fun i ↦ hx (j i))).trans
      (le_add_of_nonneg_right (NativeParity.penalty_nonneg _ _))
  exact (hu s).trans ((le_of_not_gt h).trans (le_add_of_nonneg_left hδ))

noncomputable def charge (q a m t L r l b : ℕ) :=
  cost q a m t L r l + ((t*(2*m+1):ℕ):ℝ)*(1/2:ℝ)^b

theorem charge_nonneg (q a m t L r l b : ℕ) : 0 ≤ charge q a m t L r l b :=
  add_nonneg (cost_nonneg _ _ _ _ _ _ _) (by positivity)

variable [NeZero q] {w L b : ℕ} (r l : ℕ)
local notation "µ" => UniformInterval.sample q r l

theorem batch (hq : q = 2^w) (hL : 2*m+1 ≤ L) (hb : t*(2*m+1)*b ≤ n) (hd : Fits d m)
    (Z : Secret → Raw) (D : Secret → Raw → Bool) (hD : ∀ s, Reads d (D s)) :
    (𝔼 s, |run µ s (Z s) (observer (D s)) - run µ s 0 (observer (D s))|) ≤
      charge q a m t L r l b := by
  refine average hb _ (cost_nonneg _ _ _ _ _ _ _) ?_
    (fun s e hs ↦ fixed r l hq hL e s hs hd (hD s) (Z s))
  intro s
  have h₀ := NativeParity.run_range µ s (Z s) (observer (D s))
  have h₁ := NativeParity.run_range µ s 0 (observer (D s))
  exact abs_sub_le_of_nonneg_of_le h₀.1 h₀.2 h₁.1 h₁.2

end

/-! ## Arbitrary translations and a uniform batch in the comparison game -/

section
variable {n a m t d q : ℕ}
local notation "Secret" => Bits n
local notation "Raw" => BatchTranscript (ZMod q) n a

theorem translate {D : Raw → Bool} (h : Reads d D) (Z : Raw) :
    Reads d (fun X ↦ D (X + Z)) := by
  refine MajorityBasis.subst h (fun X ↦ X+Z) ?_
  intro f hf
  apply MajorityBasis.Degree.var
  rcases hf with ⟨g,rfl⟩ | ⟨i,g,rfl⟩
  · exact Or.inl ⟨fun v ↦ g (v+Z.2),rfl⟩
  exact Or.inr ⟨i,fun row v ↦ g (row+Z.1 i) (v+Z.2),rfl⟩

variable [NeZero q] {w L b : ℕ} (r l : ℕ)
local notation "µ" => UniformInterval.sample q r l

theorem between (hq : q = 2^w) (hL : 2*m+1 ≤ L) (hb : t*(2*m+1)*b ≤ n) (hd : Fits d m)
    (Y Z : Secret → Raw) (D : Secret → Raw → Bool) (hD : ∀ s, Reads d (D s)) :
    (𝔼 s, |run µ s (Y s) (observer (D s)) - run µ s (Z s) (observer (D s))|) ≤
      charge q a m t L r l b := by
  have h := batch r l hq hL hb hd (fun s ↦ Y s - Z s) _
    (fun s ↦ translate (hD s) (Z s))
  simpa only [observer,run,add_assoc,sub_add_cancel,add_zero] using h

theorem uniform (hq : q = 2^w) (hL : 2*m+1 ≤ L) (hb : t*(2*m+1)*b ≤ n) (hd : Fits d m)
    (Z : Secret → Raw) (D : Secret → Raw → Bool) (hD : ∀ s, Reads d (D s)) :
    (𝔼 s, |run µ s (Z s) (observer (D s)) - score ($ᵗ Raw) (observer (D s))|) ≤
      charge q a m t L r l b := by
  have he (s : Secret) := NativePublic.all_random µ s (Z s) (observer (D s))
  simp only [← he]
  have hh (s : Secret) :
      |run µ s (Z s) (observer (D s)) -
        𝔼 v, run µ s ((0,v) + Z s) (observer (D s))| ≤
      𝔼 v, |run µ s (Z s) (observer (D s)) -
        run µ s ((0,v) + Z s) (observer (D s))| := by
    refine le_trans ?_ (abs_expect_le _ _)
    rw [expect_sub_distrib,expect_const univ_nonempty]
  refine (expect_le_expect fun s _ ↦ hh s).trans ?_
  rw [expect_comm]
  exact expect_le univ_nonempty fun v _ ↦
    between r l hq hL hb hd Z (fun s ↦ (0,v)+Z s) D hD

end

end FormalProof4FHE.LWE.GSWOneCircular.PolynomialBatch
