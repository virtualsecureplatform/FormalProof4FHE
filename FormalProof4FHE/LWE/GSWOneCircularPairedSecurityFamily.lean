import FormalProof4FHE.LWE.GSWOneCircularPairedSecurityRadius

/-! # Paired LWE security for the same secret with transposed public masks -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedSecurity

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeExtend (medium overhead hashCost hash_small hash_bound movementPoly)
open NativeResize (liftTest gates movement)
open Extrapolate (score)
open FormalProof4FHE.BlockBinary
open PairedRows (SingleBound circuitCost)
open PairedCompression (switchCost errorCost Covers allowance)
open NativeCoupled (samples length_eq common independent uniform)

/-! ## Uniform circuit budgets and negligible switching cost -/

section

variable (k : ℕ) {d m : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "D" => cubic k

open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

noncomputable def degree : Polynomial ℕ := (Polynomial.X+1)^3

theorem degree_eval : degree.eval k = D := by
  simp only [degree,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  rfl

noncomputable def price : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let a := w*(4*w + 2)
  let dot := fun n b : Polynomial ℕ ↦ n*((b+w*(2*a))+a)
  let row := dot degree 0 + (dot degree 0+0+a) + a
  let entry := row + (dot degree row + 0 + a)
  let v := (entry+a) + (dot size (entry+a) + 0 + a)
  let side := (size+1)*samples*w*v
  side+side

theorem price_eval : price.eval k = circuitCost N D M W := by
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_ofNat,
    size_eq,degree_eval,length_eq]
  rfl

noncomputable def cost :=
  switchCost k N D M (radius k) (retries k) (innerRadius k)

theorem cost_small : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  have h : negligible (fun i ↦ ENNReal.ofReal (Reduction.loss ((dimension i+1)*count i)
      (radius i) (retries i) (dimension i*(cubic i*innerRadius i+innerRadius i)))) := by
    have hx := small_loss samples (size*(degree+1)) radius innerRadius
      ((eventually_ge_atTop 64).mono fun i hi ↦ space i hi)
    simpa only [length_eq,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq,
      degree_eval,mul_assoc,add_mul,one_mul] using hx
  have hh := DiscreteGaussianTail.half_pow_negligible
  have he := negligible_ofReal_add h h
  exact negligible_ofReal_add (negligible_ofReal_add he (negligible_ofReal_add hh hh)) he

end

/-! ## Pseudorandom responses with a common binary secret and transposed public masks -/

section

variable (k : ℕ) {d m : ℕ}

open NativeLinearHint (Efficient signals test reroll offset advantageAt)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "E" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Keys" => Bits (dimension k)

def Described (Z : E) (F : Test) :=
  ∃ (L : Type) (hL : Fintype L) (z : Keys → L), @Fintype.card L hL ≤ allowance k ∧ Covers Z F z

def Available (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i) :=
  ∀ᶠ i in atTop, Described i (Z i) (F i)

/-- Both noisy response vectors may be read in full. A label only
needs to describe the effect of the public translation on this test. -/
theorem separate (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) (ha : Available Z F) :
    negligible (fun i ↦ ENNReal.ofReal |common i (Z i) (F i) - independent i (Z i) (F i)|) := by
  obtain ⟨δ,hδ,hd⟩ := single hl samples (price+P)
  have hr := negligible_ofReal_add (scaled size hδ) (scaled size hδ)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add hr cost_small) hr)
  filter_upwards [ha,eventually_ge_atTop 17] with i hi hk
  obtain ⟨L,hL,z,hz,hc⟩ := hi
  have h := hd i
  rw [length_eq,Polynomial.eval_add,price_eval] at h
  apply ENNReal.ofReal_le_ofReal
  simp only [size_eq]
  exact PairedRows.finite i (show modulus i = 2^width i by unfold modulus; rfl)
    (innerNoise i) (radius i) (retries i) (innerRadius i) (Z i) (F i) (inner_bound i)
    z hc (PairedCompression.enough hk hz) (hf i)
    (h _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (fits i)))) (h _ le_rfl)

theorem secure (hl : Hard cubic) (P : Polynomial ℕ)
    (Z : ∀ i, NativeTranspose.Interior i) (F : ∀ i, NativeCoupled.Test i)
    (hf : Efficient F P) (ha : Available Z F) :
    negligible (fun i ↦ ENNReal.ofReal |common i (Z i) (F i) - uniform (Z i) (F i)|) := by
  refine negligible_of_le ?_ (negligible_ofReal_add (separate hl P Z F hf ha)
    (NativeCoupled.public_independent (raise_dimension fits hl) P Z F hf))
  exact fun _ ↦ ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

/-- With an exact transpose every polynomial-size randomized observer qualifies. -/
theorem transpose (hl : Hard cubic) (P : Polynomial ℕ)
    (F : ∀ i, NativeCoupled.Test i) (hf : Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal |common i 0 (F i) - uniform 0 (F i)|) := by
  refine secure hl P (fun _ ↦ 0) F hf (Eventually.of_forall fun i ↦ ?_)
  refine ⟨Unit,inferInstance,fun _ ↦ (),?_,PairedCompression.covers_zero (F i)⟩
  rw [Fintype.card_unit]
  unfold allowance
  exact Nat.one_le_pow _ _ (by decide)

end

/-! ## The fresh challenge and the original GSW comparison with a short description -/

section

variable (k : ℕ) {d m : ℕ}

open NativeLinearHint (Efficient signals test reroll offset advantageAt)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "E" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k

theorem described_reroll (Z : E) (a : Fin (publicSamples k)) (F : Test)
    (h : Described k Z F) : Described k Z (reroll k a F) := by
  obtain ⟨L,hL,z,hc,hz⟩ := h
  refine ⟨L,hL,z,hc,?_⟩
  intro s t he
  funext T A v w
  simp only [PairedCompression.translated,PairedCompression.observe,NativeLinearHint.reroll_mean,
    NativeLinearHint.raiseAt]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  have hh := congrFun (congrFun (congrFun (congrFun (hz s t he) T) A)
    (v + Pi.single (NativeLinearHint.slot k a) u)) w
  simpa only [PairedCompression.translated,PairedCompression.observe,sub_add_eq_add_sub] using hh

theorem challenge (hl : Hard cubic) (a : NativePublic.Index) (P : Polynomial ℕ)
    (F : ∀ i, NativeCoupled.Test i) (hf : Efficient F P) (ha : Available offset F) :
    negligible (fun i ↦ ENNReal.ofReal (advantageAt i true (a i) (F i))) := by
  let G := fun i ↦ reroll i (a i) (F i)
  have hg : Efficient G P := fun i ↦ NativeLinearHint.reroll_gates i _ (hf i)
  have hb : Available offset G := ha.mono fun i hi ↦ described_reroll i _ _ _ hi
  refine negligible_of_le ?_ (negligible_ofReal_add
    (secure hl P offset F hf ha) (secure hl P offset G hg hb))
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [advantageAt,NativeLinearHint.random_score,NativeLinearHint.genuine_score,
    ite_true,G,NativeLinearHint.uniform_reroll]
  rw [abs_sub_comm (common i (offset i) (reroll i (a i) (F i)))]
  exact abs_sub_le _ _ _

/-- Transfer to the original fresh GSW key, for a short description of
the effect of the gadget translation on the converted observer. -/
theorem original (hl : Hard cubic) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (ha : Available offset (fun i ↦ test i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) :=
  NativeSplitHint.original (raise_dimension fits hl) P d hd
    (secure hl _ offset _ (NativeLinearHint.efficient P d hd) ha)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedSecurity
