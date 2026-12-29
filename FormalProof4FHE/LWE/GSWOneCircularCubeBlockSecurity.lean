import FormalProof4FHE.LWE.GSWOneCircularCubeBlockDisplay

/-! # A free block of bounded query complexity in the stored game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CubeBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)
open NativeCube (Tree Room)
open CubeProbe (Low)
open PairBalance (test)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open ActiveProducts (correction)
open FreeSet (aux)
open LabeledProjection (Simulates)
open DigitSlice (Observers)

/-! ## Space for the projection labels and the degree -/

section

variable {k n u r a b l t : ℕ}
local notation "N" => dimension k
local notation "w" => width (FreeSet.index k)
local notation "layout" => Fin n ⊕ Fin u ≃ Fin (dimension k)

def labels (k : ℕ) := (Nat.log 2 (dimension k) + 1) * aux k

theorem fit (k : ℕ) : (dimension k+1)^(aux k) ≤ 2^(labels k) := by
  rw [labels,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (dimension k)) _

def Fits (k n r b a : ℕ) :=
  Room n (r+1) (r+1+1) b (a+1+labels k+width (FreeSet.index k))

theorem power (e : layout) (hr : Fits k n r b a) : 2^(r+1) ≤ N := by
  have hn := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hn
  unfold Fits Room at hr
  refine le_trans ?_ (hr.trans ((Nat.le_add_right _ u).trans_eq hn))
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by omega))

noncomputable def rate (k : ℕ) (ε : ℝ) :=
  2 * ((dimension k:ℝ) * FourProbe.cost k (ε +
    ((1/2:ℝ)^width (FreeSet.index k) + (1/2:ℝ)^width (FreeSet.index k))))

theorem price (e : layout) (hr : Fits k n r b a) {ε : ℝ} (he : 0 ≤ ε) :
    CubeProbe.error k r w ε ≤ rate k ε := by
  unfold CubeProbe.error rate
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (2:ℝ)^(r+1) ≤ (N:ℝ) by exact_mod_cast power e hr) ?_) (by positivity)
  unfold FourProbe.cost FourProbe.one IntervalBits.loss Reduction.loss
  positivity

end

/-! ## One negligible rate for all admissible layouts and degrees -/

section

open Tangent.Clique.Direct.Flip.Original (size_eq)

theorem rate_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (rate i (ε i))) := by
  have hx := negligible_ofReal_add he (negligible_ofReal_add FreeSet.decay FreeSet.decay)
  have hy := negligible_ofReal_add hx hx
  have hz := negligible_ofReal_add ActiveProducts.loss_small (negligible_ofReal_add hy hy)
  have hp := scaled size (scaled rowPolynomial (scaled ((Polynomial.X+1)^2) hz))
  simpa only [rate,FourProbe.cost,FourProbe.one,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,size_eq,rowPolynomial_eval,← two_mul]
    using! negligible_ofReal_add hp hp

noncomputable def total (k : ℕ) (ε : ℝ) :=
  IntervalBits.loss k (width (FreeSet.index k)) + rate k ε + rate k ε

theorem total_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (total i (ε i))) :=
  negligible_ofReal_add (negligible_ofReal_add ActiveProducts.loss_small (rate_small he))
    (rate_small he)

end

/-! ## The real and zero branches for one layout -/

section

variable {k n u r a b l t : ℕ}
local notation "free" => Bits n
local notation "out" => Bits u
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

open IntervalDepth (law)

open IntervalFifteen (bias)

def Within (F : offer) :=
  ∃ (d o : ℕ) (p : Fin d ⊕ Fin o ≃ Fin (dimension k)) (r b a : ℕ),
    Fits k d r b a ∧ Low (display p (fun _ ↦ F)) r b a

theorem constant (F : offer) :
    Low (fun _ : free ↦ F) r b a := by
  refine ⟨Unit,inferInstance,by simpa using Nat.one_le_two_pow (n := a),fun _ ↦ (),
    fun _ X _ ↦ test k F X,fun _ X ↦ ?_,fun _ _ ↦ rfl⟩
  obtain ⟨h,g⟩ := AdaptiveOmission.unit k F X
  exact NativeCube.dual_mono (NativeCube.dual_constant (by rwa [abs_of_nonneg h]))
    (one_le_pow₀ (by norm_num))

theorem conditional (P : Polynomial ℕ) {F : free → offer}
    (hf : ∀ x, Mixture wire (F x) (P.eval k))
    (hr : Fits k n r b a) (hd : Low (display e F) r b a) (h₀ : Low F r b a)
    {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ D : offer, Mixture wire D ((P + queryPoly P).eval k) → Simulates k D ε)
    (v : out) :
    (𝔼 x, |law k µ mark (key e v x) (F x) - score fair (F x)|) +
      (𝔼 x, |law k µ 0 (key e v x) (F x) - score fair (F x)|) ≤ total k ε := by
  have hp := price e hr he
  exact add_le_add ((real e P hf (fit k) hr he hu hd v).trans (add_le_add le_rfl hp))
    ((zero e P hf (fit k) hr he hu h₀ v).trans hp)

theorem finite (P : Polynomial ℕ) {F : offer} (hf : Mixture wire F (P.eval k))
    (hc : Within F) {ε : ℝ} (he : 0 ≤ ε)
    (hu : ∀ D : offer, Mixture wire D ((P + queryPoly P).eval k) → Simulates k D ε) :
    bias k mark F + bias k 0 F ≤ total k ε := by
  obtain ⟨d,o,p,r',b',a',hr,hd⟩ := hc
  rw [IntervalFifteen.bias,IntervalFifteen.bias,BlockLWE.split p,
    BlockLWE.split p (fun s ↦ |law k µ 0 s F - score fair F|),
    ← Finset.expect_add_distrib]
  exact Finset.expect_le Finset.univ_nonempty fun v _ ↦
    conditional p P (fun _ ↦ hf) hr hd (constant F) he hu v

end

/-! ## Security of the existing stored game from an internal query bound -/

section

variable {k n u r a b l t : ℕ}
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

/-- The query tree may depend on the entire raw view. Its queries are
evaluated on the free bits, which control the internal high products. -/
def Queries (F : offer) (r b : ℕ) :=
  ∀ X : Obs, Tree r b (fun x ↦ test k F (X+(0,correction k (chosen e x))))

theorem within {F : offer} (hr : Fits k n r b 0) (hd : Queries e F r b) :
    Within F := by
  refine ⟨n,u,e,r,b,0,hr,CubeProbe.low fun X ↦ ?_⟩
  simp only [at_view]
  exact NativeCube.tree_dual (hd X)

end

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, ∀ F : ViewObserver i, Mixture (wires i) F (P.eval i) → Within F →
        IntervalFifteen.bias i (stamp (native i) (publicSamples i)) F +
          IntervalFifteen.bias i 0 F ≤ ε i := by
  obtain ⟨δ,hd,hu⟩ := LabeledProjection.family hl (P + queryPoly P)
  refine ⟨_,total_small hd,fun i _ hf hc ↦ finite P hf hc ?_ (hu i)⟩
  exact (abs_nonneg _).trans (hu i _ (ShiftBounds.constant i false _) (fun _ ↦ false) 0)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (hc : ∀ᶠ i in atTop, Within (F i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,h⟩ := uniform hl P
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hc] with i hi
  exact ENNReal.ofReal_le_ofReal ((IntervalFifteen.compare i (F i)).trans (h i _ (hf i) hi))

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P → (∀ᶠ i in atTop, Within (F i)) →
      DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.CubeBlock
