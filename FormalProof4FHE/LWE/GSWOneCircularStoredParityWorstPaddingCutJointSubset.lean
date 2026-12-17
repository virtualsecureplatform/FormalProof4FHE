import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointGates

/-! # From joint independence to a tail bound on a subset -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


theorem rare_up {m a b : ℕ} (ha : rareThreshold k m a) (hab : a ≤ b) :
    rareThreshold k m b :=
  ⟨ha.1,ha.2.1.trans (by omega),ha.2.2.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem rare_cutoff (m : ℕ) (hm : 0 < m) :
    ∃ t, rareThreshold k m t ∧ ∀ j, rareThreshold k m j ↔ t ≤ j := by
  have h : ∃ t, rareThreshold k m t := by
    let b := 2*m*(k+1)
    refine ⟨m+b,hm,by omega,?_⟩
    change b ≤ (2*(m+b)-m)^2
    exact (show b ≤ 2*(m+b)-m by omega).trans (Nat.le_self_pow (by decide) _)
  exact ⟨Nat.find h,Nat.find_spec h,fun _ ↦
    ⟨Nat.find_min' h,rare_up k (Nat.find_spec h)⟩⟩

theorem hit_mask (U P : Finset (Fin N)) (h : Disjoint P U) (s y : Secret k) :
    hitCount k P (maskOff k U s) y = hitCount k P s y := by
  apply Finset.sum_congr rfl
  intro i hi'
  simp [maskOff,Finset.disjoint_left.mp h hi']

theorem hit_output (U P : Finset (Fin N)) (h : Disjoint P U) (g : System k → Secret k)
    (c : Bool) (t : ℕ) (s : Secret k) (X : System k) :
    outputValue k (hitTest k P g c t (maskOff k U s)) X =
      flag (t ≤ hitCount k P s (fun i ↦ g X i ^^ c)) := by
  have hv (F : System k → Bool) :
      outputValue k F X = if F X then 1 else 0 := by
    cases hx : F X <;> simp [outputValue,hx]
  simp only [hv,hitTest,hit_mask k U P h,decide_eq_true_eq,flag]
  split <;> simp_all

theorem hit_independent (U P : Finset (Fin N)) (h : Disjoint P U) (g : System k → Secret k)
    (c : Bool) (t : ℕ) (ht : rareThreshold k P.card t) :
    jointIndependent k U (hitTest k P g c t) ≤ Real.exp (-(k+1:ℝ)) := by
  change (𝔼 s : Secret k, 𝔼 X, outputValue k (hitTest k P g c t (maskOff k U s)) X) ≤ _
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := System k))
    (Real.exp (-(k+1:ℝ)))]
  apply Finset.expect_le_expect
  intro X _
  simp only [hit_output k U P h]
  exact hit_tail k P _ t ht

noncomputable def rareAgainst (hk : 3 ≤ k) (r : Slots k) (S P : Finset (Fin N))
    (u : Secret k → System k → Secret k) (g : System k → Secret k) (c : Bool) :=
  rowMean k hk r (fun s e A ↦ flag (rareThreshold k P.card
    (hitCount k P (u s (equations k A s e)) (fun i ↦ g (omitInternal k S A s e) i ^^ c))))

theorem rare_against_bound (hk : 3 ≤ k) (r : Slots k) (U S P : Finset (Fin N))
    (u : Secret k → System k → Secret k) (g : System k → Secret k) (c : Bool) (h : Disjoint P U) (hp : 0 < P.card)
    (loss ε : ℝ) (he : ∀ t, loss +
      |jointRead k hk r U S (hitTest k P g c t) u - jointIndependent k U (hitTest k P g c t)| ≤ ε) :
    loss + rareAgainst k hk r S P u g c ≤
      ε + Real.exp (-(k+1:ℝ)) := by
  obtain ⟨t,ht,hh⟩ := rare_cutoff k P.card hp
  have hx : rareAgainst k hk r S P u g c =
      jointRead k hk r U S (hitTest k P g c t) u := by
    simp only [rareAgainst,jointRead,hit_output k U P h,hh]
  rw [hx]
  have hb := hit_independent k U P h g c t ht
  have hd := he t
  linarith only [hd,hb,le_abs_self (jointRead k hk r U S (hitTest k P g c t) u -
    jointIndependent k U (hitTest k P g c t))]

noncomputable def rareRead (hk : 3 ≤ k) (r : Slots k) (S P : Finset (Fin N))
    (f g : System k → Secret k) (c : Bool) :=
  rareAgainst k hk r S P (fun _ ↦ f) g c

theorem rare_read_bound (hk : 3 ≤ k) (r : Slots k) (U S P : Finset (Fin N))
    (f g : System k → Secret k) (c : Bool) (h : Disjoint P U) (hp : 0 < P.card)
    (ε : ℝ) (he : ∀ t, equationRisk k f (narrowPrecision k) +
      jointDeviation k hk r U S f (hitTest k P g c t) ≤ ε) :
    equationRisk k f (narrowPrecision k) + rareRead k hk r S P f g c ≤
      ε + Real.exp (-(k+1:ℝ)) := by
  exact rare_against_bound k hk r U S P (fun _ ↦ f) g c h hp _ ε he

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
