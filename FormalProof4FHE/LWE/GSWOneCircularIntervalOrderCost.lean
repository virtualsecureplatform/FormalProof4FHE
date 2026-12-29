import FormalProof4FHE.LWE.GSWOneCircularIntervalOrderCenters

/-! # Counting only the selected high response digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open FreeSet (aux)

open IntervalBits (out)

open DigitErase (Limited)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

open OuterLWE (Close)
open ResponseOrder (smooth stop Charged Route)

/-! ## A different invariant remainder for each hidden set -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Rows" => Finset (Fin (dimension k))
local notation "w" => width (FreeSet.index k)
local notation "D₀" => aux k
local notation "δ₀" => IntervalBits.loss k (width (FreeSet.index k))
local notation "µ" => noise k
local notation "S" => StoredParity.Circuit.wires k
local notation "pureD" f:arg => (fun X ↦ (pure (f X) : ProbComp Bool))
local notation "fee" ε:arg => IntervalFifteen.price k ε
local notation "level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "top" => (fun _ : Fin (count k) ↦ width k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

def Admissible (D : offer) (δ : ℝ) :=
  ∃ (T : Finset Rows) (_ : Large k T) (p : T → ℝ),
    (𝔼 A : T, p A) ≤ δ ∧ ∀ A : T, ∃ G : Fun,
      Unchanged k A.val G ∧ Limited k (out k D-G) (p A)

theorem bound (hk : FreeSet.Ready k) {D : offer} {b : ℕ} (hd : Mixture S D b)
    {ε : ℝ} (hc : ∀ f : view → Bool, Builds S {f} b → Close k µ (pureD f) D₀ ε)
    {δ : ℝ} (hf : Admissible k D δ) :
    adv D ≤ δ + δ + δ₀ + fee ε + fee ε := by
  obtain ⟨T,ht,p,hp,he⟩ := hf
  let _ : Nonempty T := nonempty k ht
  refine (finite k hk ht hd hc).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine le_trans ?_ (add_le_add (add_le_add hp hp) le_rfl)
  rw [← Finset.expect_const (ι := T) Finset.univ_nonempty δ₀,
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  obtain ⟨G,hg,hf⟩ := he A
  exact compare k hg hf

theorem many {D : offer} {T : Finset Rows} (ht : Large k T) {δ : ℝ}
    (hf : ∀ A ∈ T, ∃ G, Unchanged k A G ∧ Limited k (out k D-G) δ) :
    Admissible k D δ := by
  let _ : Nonempty T := nonempty k ht
  exact ⟨T,ht,fun _ ↦ δ,(Finset.expect_const Finset.univ_nonempty _).le,
    fun A ↦ hf _ A.property⟩

/-- Only distinct endpoints inside A are subject to a digit check.
Keep the entire response when the gadget level is below the cutoff. -/
noncomputable def keep (A : Rows) (c : Col) :=
  if c ∈ ActiveProducts.affected k A then stop k c else W

theorem inside (A : Rows) (i j : I) (l : level) :
    keep k A (levelRow k (i,j.succ) l) =
      if (i ∈ A ∧ j ∈ A ∧ i ≠ j) ∧ W-w ≤ l.val then l.val else W := by
  have ht (c : Col) : keep k A c =
      if ActiveProducts.correction k A c ≠ 0 then stop k c else W := by
    simp [keep,ActiveProducts.affected]
  erw [ht,ResponseOrder.level k i j.succ l,ActiveProducts.pair k A i j l]
  by_cases h : (i ∈ A ∧ j ∈ A ∧ i ≠ j) ∧ W-w ≤ l.val
  · have hn : (2:R)^l.val ≠ 0 := by
      rw [show (2:R) = ↑(2:ℕ) by simp,← Nat.cast_pow]
      intro hh
      have hv : 0 < 2^l.val := by positivity
      have hlt : 2^l.val < q := by
        refine lt_of_lt_of_eq ?_ (show 2^W = q by unfold modulus; rfl)
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show l.val < W from l.isLt)
      have he := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at he
      omega
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left (neg_ne_zero.mpr hn)]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right (not_not.mpr rfl)]

theorem within (A : Rows) : keep k A ≤ top := by
  intro c
  unfold keep
  split
  · exact ResponseOrder.fits k c
  exact le_rfl

theorem covered (A : Rows) (s : Ks) :
    ∃ v, change k A s = ResponseOrder.lift k (keep k A) v := by
  have he (c : Col) : ∃ a : R, change k A s c = 2^(keep k A c)*a := by
    by_cases h : change k A s c = 0
    · exact ⟨0,by rw [h,mul_zero]⟩
    obtain ⟨i,j,l,hi,hj,hn,hl,rfl,hv⟩ := support k h
    erw [inside k A i j l,ite_eq_left (And.intro ⟨hi,hj,hn⟩ hl)]
    rcases hv with hv|hv
    · exact ⟨1,by rw [mul_one,hv]⟩
    exact ⟨-1,by rw [mul_neg_one,hv]⟩
  choose v hv using he
  exact ⟨v,funext hv⟩

theorem invariant (F : Fun) (A : Rows) : Unchanged k A (smooth k F (keep k A)) := by
  intro s B v
  obtain ⟨u,hu⟩ := covered k A s
  rw [hu,ResponseOrder.stable]

end

/-! ## Counting the response digits paid for on a chosen set -/

section

variable (k : ℕ)
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Rows" => Finset (Fin (dimension k))
local notation "plan" => Fin (count k) → ℕ
local notation "w" => width (FreeSet.index k)
local notation "level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "top" => (fun _ : Fin (count k) ↦ width k)

def spent (d e : plan) := ResponseOrder.cost k d - ResponseOrder.cost k e

theorem decreases {F : Fun} {h : ℕ} {d e : plan} (hr : Route k (Charged k F h) d e) :
    ResponseOrder.cost k e ≤ ResponseOrder.cost k d := by
  induction hr with
  | done => exact le_rfl
  | @next r e c j ht _ _ ih =>
    rw [ResponseOrder.cost_step k r c j ht]
    omega

theorem limited {F : Fun} {d e : plan} {h : ℕ} (hr : Route k (Charged k F h) d e) :
    Limited k (smooth k F d - smooth k F e) (spent k d e * (1/2:ℝ)^h) := by
  induction hr with
  | done => simpa [spent] using DigitErase.zero k
  | @next r e c j ht hc hr ih =>
    have he : spent k r e = 1 + spent k (Function.update r c j) e := by
      have hu := decreases k hr
      unfold spent
      rw [ResponseOrder.cost_step k r c j ht]
      omega
    have hu : Limited k (smooth k F r - smooth k F (Function.update r c j)) ((1/2:ℝ)^h) := by
      rw [ResponseOrder.step_eq k F r c j ht]
      exact DigitErase.of_control k hc
    rw [he,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact DigitErase.triangle k hu ih

noncomputable def bill (a : ℕ) := (↑(a^2*w^2):ℝ) * (1/2:ℝ)^w

theorem steps (A : Rows) : spent k top (keep k A) ≤ A.card^2*w^2 := by
  let T := ActiveProducts.affected k A
  have hb (c : Col) : W ≤ keep k A c + if c ∈ T then w else 0 := by
    by_cases hc : c ∈ T
    · rw [keep,ite_eq_left hc,ite_eq_left hc]
      obtain ⟨i,j,l,_,_,_,hl,rfl,_⟩ := ActiveProducts.covers k A c hc
      erw [ResponseOrder.level k i j.succ l]
      omega
    simp [keep,show _ ∉ ActiveProducts.affected k A from hc,hc]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ hb c)
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at hh
  have ht : Finset.univ.filter (fun c ↦ c ∈ T) = T := by ext; simp
  rw [ht] at hh
  have hh' : (∑ _ : Col, W) ≤ (∑ x, keep k A x) + T.card*w := by
    simpa only [Finset.sum_const,smul_eq_mul] using hh
  refine (Nat.sub_le_iff_le_add'.mpr hh').trans ?_
  rw [pow_two w,← mul_assoc]
  exact Nat.mul_le_mul_right _ (ActiveProducts.size k A)

theorem route {D : offer} {A : Rows}
    (hr : Route k (Charged k (out k D) w) top (keep k A)) :
    Limited k (out k D - smooth k (out k D) (keep k A)) (bill k A.card) := by
  have he := limited k hr
  rw [ResponseOrder.start] at he
  exact DigitErase.mono k he
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (steps k A)) (by positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalOrder
