import FormalProof4FHE.LWE.GSWOneCircularExtraPrivacySecurity

/-! # Quadratic tag projections with a polynomial list of affine representatives -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectedTags
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open FirstParity (given)
open FirstSample (sample)
open TableParity (Tags)

open NativePublic (move)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)
open LowInnerProduct (reveal)

open TaggedExact (table)

open ExtraSample (inputs)

open ExtraCircuit (deviation joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open ExtraCircuit (read known reference)
open TableMoment (mean)

/-! ## Translating the first input while retaining the exact extra sample -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "pairSig" => inputs k d n
local notation "unitCost" => scaleCost (width k) + adder (width k)
local notation "raw" s:arg => given χ (0 : Bits d → Fin n → ZMod (modulus k)) s

def move (Y : Tr) (D : Joint) : Joint := fun P ↦ D (P.1 + Y,P.2)

def phase (s : Ks) (Y : Tr) := Y.2 - binaryEmbed s ᵥ* Y.1

theorem fit (Y : Tr) {a : ℕ} {D : Joint} (hd : Mixture pairSig D a) :
    Mixture pairSig (move Y D) (price+a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hh : BatchSize pairSig W (fun P ↦ P.1 + Y) unitCost := by
    constructor
    · intro i j
      exact (plus hq (ExtraSample.left.mask i j) (constant (Y.1 i j))).budget (by omega)
    intro j
    exact (plus hq (ExtraSample.left.body j) (constant (Y.2 j))).budget (by omega)
  have he := NativeCoupled.pair _ _ (bundle hh) (bundle ExtraSample.right)
  simp only [mul_zero,add_zero] at he
  exact NativeCoupled.compose _ he hd

theorem translate (s : Ks) (Y : Tr) (F : Test) :
    score (raw s) (fun X ↦ F (X+Y)) = score (raw s) (fun X ↦ F (X+(0,phase s Y))) := by
  rw [TableParity.fixed_score,TableParity.fixed_score]
  refine Fintype.expect_equiv (Equiv.addRight Y.1) _ _ fun A ↦ ?_
  refine congrArg (expectation errs) (funext fun f ↦ congrArg (fun X ↦ accept (F X)) ?_)
  refine Prod.ext (by simp [draw]) ?_
  simp only [draw,Prod.snd_add,phase,Equiv.coe_addRight,vecMul_add]
  abel

theorem at_key (s : Ks) (F : Test) :
    score (atKey s) F = score (raw s) (fun X ↦ F (X + (0,Z s))) := by
  rw [TableParity.fixed_score,TableParity.fixed_score]
  simp only [draw,Prod.mk_add_mk,Pi.zero_apply,add_zero,add_assoc]

theorem unchanged (D : Joint) (Y : Tr) : reference c (move Y D) = reference c D := by
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  exact TableParity.translated (read c D a y) Y

def Represents (s : Ks) (D : Joint) (Y : Tr) := ∀ X V' : Tr,
  accept (D (X+(0,Z s),V')) = accept (D (X+(0,phase s Y),V'))

theorem same (s : Ks) (D : Joint) {Y : Tr} (h : Represents Z s D Y) (a : V) (y : R) :
    score (atKey s) (read c D a y) = score (raw s) (read c (move Y D) a y) := by
  rw [at_key]
  refine Eq.trans ?_ (translate χ s Y (read c D a y)).symm
  simp only [score,PartialSearch.event]
  exact congrArg (expectation (raw s)) (funext fun X ↦ h X (embed a y))

theorem known_eq (s : Ks) (D : Joint) {Y : Tr} (h : Represents Z s D Y) :
    known χ Z c s D = known χ 0 c s (move Y D) :=
  Finset.expect_congr rfl fun a _ ↦ same χ Z c s D h a _

theorem uniform_eq (s : Ks) (D : Joint) {Y : Tr} (h : Represents Z s D Y) :
    reveal χ Z (read c D) s 0 = reveal χ 0 (read c (move Y D)) s 0 := by
  rw [ExtraCircuit.independent,ExtraCircuit.independent]
  exact Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun y _ ↦ same χ Z c s D h a y

end

/-! ## Joint privacy from a short list of affine translations -/

section

variable {k d n p u B r : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "price" => FirstMask.price d n (width k)
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "pairSig" => inputs k d n

def Covered (D : Joint) (b : ℕ) :=
  ∃ L : Type, ∃ _ : Fintype L, Fintype.card L ≤ b ∧
    ∃ Y : L → Tr, ∀ s, ∃ j, Represents Z s D (Y j)

theorem select {L : Type} [Fintype L] (g : Ks → L → ℝ) (t : Ks → L) {b : ℕ} {δ : ℝ}
    (hb : Fintype.card L ≤ b) (hd : 0 ≤ δ) (hg : ∀ j, (𝔼 s, |g s j|) ≤ δ) :
    (𝔼 s, |g s (t s)|) ≤ (b:ℝ) * δ := by
  let e := Fintype.equivFin L
  have he := LowInnerProduct.choose _ (fun s j ↦ g s (e.symm j)) (fun s ↦ e (t s))
    (fun j ↦ hg _)
  simp only [Equiv.symm_apply_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hd)

theorem bound {a b : ℕ} {δ : ℝ} (hd : 0 ≤ δ)
    (hp : ∀ G : Joint, Mixture pairSig G (price+a) →
      deviation χ 0 c G ≤ δ ∧ joint χ 0 c G ≤ δ)
    (D : Joint) (hf : Mixture pairSig D a) (hc : Covered Z D b) :
    deviation χ Z c D ≤ (b:ℝ)*δ ∧ joint χ Z c D ≤ (b:ℝ)*δ := by
  obtain ⟨L,hL,hb,Y,hY⟩ := hc
  choose t ht using hY
  constructor
  · unfold deviation
    simp only [known_eq χ Z c _ D (ht _),uniform_eq χ Z c _ D (ht _)]
    exact select (fun s j ↦ known χ 0 c s (move (Y j) D) -
      reveal χ 0 (read c (move (Y j) D)) s 0) t hb hd (fun j ↦ (hp _ (fit (Y j) hf)).1)
  · have h := select (fun s j ↦ known χ 0 c s (move (Y j) D) - reference c (move (Y j) D))
      t hb hd (fun j ↦ (hp _ (fit (Y j) hf)).2)
    simp only [unchanged] at h
    unfold joint
    simp only [known_eq χ Z c _ D (ht _)]
    exact h

variable {G : Type} [AddCommGroup G]

def Reads (π : Ys →+ G) (D : Joint) :=
  ∀ (A : As) (y z : Ys), π y = π z → ∀ V' : Tr,
    accept (D ((A,y),V')) = accept (D ((A,z),V'))

theorem projected {π : Ys →+ G} {D : Joint} (hr : Reads π D)
    {L : Type} [Fintype L] {b : ℕ} (hb : Fintype.card L ≤ b)
    (Y : L → Tr) (h : ∀ s, ∃ j, π (Z s) = π (phase s (Y j))) : Covered Z D b := by
  refine ⟨L,inferInstance,hb,Y,fun s ↦ ?_⟩
  obtain ⟨j,hj⟩ := h s
  refine ⟨j,fun X V' ↦ hr _ _ _ ?_ V'⟩
  simp only [map_add,hj]

theorem image {L : Type} [Fintype L] {b : ℕ} (hb : Fintype.card L ≤ b)
    (y : L → Ys) {π : Ys →+ G} {D : Joint} (hr : Reads π D)
    (h : ∀ s, ∃ j, π (Z s) = π (y j)) : Covered Z D b := by
  refine projected Z hr hb (fun j ↦ (0,y j)) ?_
  simpa only [phase,vecMul_zero,sub_zero] using h

end

/-! ## Uniform bounds for quadratic projections and the exact extra sample -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "w" i:arg => width (FreeSet.index i)
local notation "d" i:arg => aux i
local notation "n" i:arg => Nat.choose (aux i) 2
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "sig" i:arg => inputs (FreeSet.index i) (aux i) (Nat.choose (aux i) 2)
local notation "Joint" i:arg => (Table i × Table i) → ProbComp Bool

open ExtraPrivacy (ignore)
local notation "ordinary" i:arg => (0 : Tags) i
local notation "reader" i:arg => Table i → ProbComp Bool
local notation "wire" i:arg => IntervalTriangle.signals i

def Safe (Z : Tags) (C : ℕ → ℕ) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (c : Cols i) (D : Joint i),
      Mixture (sig i) D (P.eval i) → Covered (Z i) D (C i) →
        deviation (χ i) (Z i) c D ≤ δ i ∧ joint (χ i) (Z i) c D ≤ δ i

theorem secure (hl : regular) (Z : Tags) (Q : Polynomial ℕ) :
    Safe Z (fun i ↦ Q.eval i) := by
  intro P
  obtain ⟨δ,hd,hs⟩ := ExtraPrivacy.ordinary hl (FirstMask.budget P)
  refine ⟨_,scaled Q hd,?_⟩
  filter_upwards [hs] with i hi
  have h0 := hi.1
  refine ⟨by positivity,fun c D hf hc ↦ ?_⟩
  exact bound _ _ c h0
    (fun G hg ↦ hi.2 c G (TableMoment.grow hg (CleanSample.budget_bound i P))) D hf hc

theorem challenge (hl : regular) (Z : Tags) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (c : Cols i) (D : Joint i),
        Mixture (sig i) D (P.eval i) → Covered (Z i) D (Q.eval i) →
          ExtraSample.gap (χ i) (Z i) c D ≤ δ i := by
  obtain ⟨δ,hd,hs⟩ := secure hl Z Q P
  refine ⟨δ,hd,?_⟩
  filter_upwards [hs] with i hi
  exact ⟨hi.1,fun c D hf hc ↦ (ExtraCircuit.control _ _ _ _).trans (hi.2 c D hf hc).1⟩

theorem table (hl : regular) (Z : Tags) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ F : reader i, Mixture (wire i) F (P.eval i) →
        Covered (Z i) (ignore F) (Q.eval i) → mean (χ i) (Z i) F ≤ δ i := by
  obtain ⟨δ,hd,hs⟩ := secure hl Z Q P
  refine ⟨δ,hd,?_⟩
  filter_upwards [hs,ExtraPrivacy.room] with i hi hw
  have hn : 0 < n i := lt_of_lt_of_le (by omega : 0 < d i + 1 + w i) hw.2.1
  refine ⟨hi.1,fun F hf hc ↦ ?_⟩
  rw [← ExtraPrivacy.same _ _ ⟨0,hn⟩]
  exact (hi.2 _ _ (ExtraPrivacy.lift hf) hc).2

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectedTags
