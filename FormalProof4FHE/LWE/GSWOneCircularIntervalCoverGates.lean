import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCircuit
import FormalProof4FHE.LWE.GSWOneCircularMaskCellArithmetic
import FormalProof4FHE.LWE.GSWOneCircularTensorPlanted

/-! # Circuit cost of the real-branch compiler and binary retargeting -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates
open GSWSampling GSWStoredSecurityView GSWMixedStoredView GSWQuadraticPreimage
open GSWBinaryRandomization GSWTranscriptCompiler
open Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

variable {q n m r w a b : ℕ} [NeZero q]
local notation "Wide" => BatchTranscript (ZMod q) n (r+m)
local notation "Raw" => BatchTranscript (ZMod q) n m

def shifted (C : Compiler (ZMod q) n r m) (z : Fin m → ZMod q) (x : Wide) : Raw :=
  let y := (sourceEquiv C x).2
  (y.1,y.2+z)

def shiftCost (w a : ℕ) := a + scaleCost w + 2*adder w

theorem shift (hq : q = 2^w) {C : Compiler (ZMod q) n r m}
    (hc : BatchSize (batch q n r w) w C a) (z : Fin m → ZMod q) :
    BatchSize (batch q n (r+m) w) w (shifted C z) (shiftCost w a) := by
  let U := fun x : Wide ↦ (splitEquiv (ZMod q) n r m x).1
  have hw : pull U (batch q n r w) ⊆ batch q n (r+m) w := by
    rintro _ ⟨_,⟨⟨i,j,u⟩,rfl⟩,rfl⟩
    exact ⟨(i,Fin.castAdd m j,u),by cases i <;> rfl⟩
  have liftWord {f : BatchTranscript (ZMod q) n r → ZMod q}
      (hf : Has (batch q n r w) w f a) :
      Has (batch q n (r+m) w) w (fun x ↦ f (U x)) a := by
    have ht := Builds.series (.wires hw) (hf.subst U)
    unfold pull Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires at ht
    rw [← Set.range_comp,zero_add] at ht
    exact ht
  have h := input (q := q) (n := n) (m := r+m) (w := w)
  constructor
  · intro i j
    change Has _ _ (fun x : Wide ↦ x.1 i (Fin.natAdd r j) - (C (U x)).1 i j) _
    simp only [sub_eq_add_neg]
    exact (plus hq (h.mask i _) (negate hq (liftWord (hc.mask i j)))).budget
      (by unfold shiftCost; omega)
  · intro j
    exact (plus hq (plus hq (h.body (Fin.natAdd r j)) (liftWord (hc.body j)))
      (constant (z j))).budget (by unfold shiftCost; omega)

def flipCost (n w : ℕ) := scaleCost w + n*(scaleCost w + adder w + scaleCost w + adder w)
    + adder w + adder w

theorem flip (hq : q = 2^w) (s : Shape n m) (v : Fin m → ZMod q) (t : Fin n → Bool) :
    BatchSize (batch q n m w) w (transformTranscript s v t) (flipCost n w) := by
  have h := input (q := q) (n := n) (m := m) (w := w)
  have hm (i : Fin n) (j : Fin m) : Has (batch q n m w) w
      (fun x : Raw ↦ transformChallenge s v t x.1 i j) (scaleCost w + adder w) := by
    simp only [transformChallenge,sub_eq_add_neg]
    simpa only [zero_add,add_zero,scaleCost] using!
      plus hq (times hq (h.mask i j) (challengeMultiplier s t i j))
        (constant (-correction s v t i j))
  constructor
  · exact fun i j ↦ (hm i j).budget (by unfold flipCost; omega)
  · intro j
    have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq (fun i (x : Raw) ↦ maskEmbed (R := ZMod q) t i * transformChallenge s v t x.1 i j)
      (fun i ↦ times hq (hm i j) (maskEmbed (R := ZMod q) t i)) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at hs
    exact (plus hq (plus hq (times hq (h.body j) (rowSign (s j) t)) hs)
      (constant (signal s v (maskEmbed t) j))).budget (by unfold flipCost scaleCost; omega)

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p

def gates (n m w a b : ℕ) :=
  (n+1)*m*w*shiftCost w a + ((n+1)*m*w*flipCost n w + b)

theorem test (hq : q = 2^w) {C : Compiler (ZMod q) n r M}
    (hc : BatchSize (batch q n r w) w C a)
    (R rounds : ℕ) {D : Observer g n p} (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q n (r+M) w) (WeakCompiler.test g p R rounds D C)
      (gates n M w a b) := by
  let F := fun t (x : BatchTranscript (ZMod q) n M) ↦ storeTranscript g
    (transformTranscript (shape g n p) (GSWMixedStoredView.weight g n p) t x)
  have hf (t : Fin n → Bool) : Builds (batch q n M w) (pull (F t) (stored g p n w))
      ((n+1)*M*w*flipCost n w) := by
    have h := bundle (flip hq (shape g n p) (GSWMixedStoredView.weight g n p) t)
    unfold stored pull F
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
    exact h
  have hr := randomized ($ᵗ (Fin n → Bool)) F D hf hd
  have hu := randomized (ProbComp.sampleIID M (UniformInterval.sample q R rounds))
    (shifted C) (WeakCompiler.retarget g p D) (fun z ↦ bundle (shift hq hc z)) hr
  unfold WeakCompiler.test Reduction.reduce Reduction.transform NoiseFlooding.flood
  simp only [bind_assoc,pure_bind]
  exact hu

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (Plan candidate)

noncomputable def gatePoly (A B : Polynomial ℕ) :=
  let d := Tangent.Clique.Direct.Flip.Original.size
  let w := (Polynomial.X + 1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let f := v + d*(v+u+v+u) + u + u
  let c := (d+1)*rowPolynomial*w
  c*(A+v+2*u) + (c*f+B)

theorem gate_eval (A B : Polynomial ℕ) (k : ℕ) :
    (gatePoly A B).eval k = gates (dimension k) (count k) (width k) (A.eval k) (B.eval k) := by
  simp only [gatePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq,rowPolynomial_eval]
  rfl

variable {rows : ℕ → ℕ} (O : ∀ k, ViewObserver k)

def PlanSize (C : ∀ k, Plan k (rows k)) : Prop :=
  ∃ A : Polynomial ℕ, ∀ᶠ k in Filter.atTop,
    BatchSize (batch (modulus k) (dimension k) (rows k) (width k)) (width k) (C k) (A.eval k)

def ValidatorSize : Prop :=
  ∀ j, ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop,
    Mixture (stored (native k) (publicSamples k) (dimension k) (width k))
      (IntervalCover.observer (candidate O j) k) (B.eval k)

theorem tests (C : ∀ k, Plan k (rows k)) (hc : PlanSize (rows := rows) C)
    (hv : ValidatorSize O) : Tests (a := rows) O C := by
  obtain ⟨A,ha⟩ := hc
  intro j
  obtain ⟨B,hb⟩ := hv j
  refine ⟨gatePoly A B,?_⟩
  filter_upwards [ha,hb] with k h₁ h₂
  rw [gate_eval]
  exact test (native k) (publicSamples k) (show modulus k = 2^width k by unfold modulus; rfl)
    h₁ (radiusAt k + slack k) (retries k) h₂

section Planted
open Tensor.Frame Tensor.Frame.Uniform Tensor.Frame.Systematic Tensor.Frame.Divisor
open Tensor.Frame.Target Tensor.Frame.Target.Planted

noncomputable def helpers (k : ℕ) := trials 8 k * Tensor.width k

noncomputable def samples : Polynomial ℕ :=
  dimPoly^2 * 8 * Tensor.widthPoly + rowPolynomial

theorem samples_eval (k : ℕ) : samples.eval k = helpers k + count k := by
  simp only [samples,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,dim_eval,Tensor.width_eval,rowPolynomial_eval,helpers,trials]

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (Tensor.widthPoly.eval k) →
    Proposal (dimension k) (Tensor.widthPoly.eval k))

noncomputable def planAt : ∀ k, WeakCompiler.Plan k (helpers k) :=
  IntervalCover.plan (r := helpers)
    (IntervalCover.solve (r := Tensor.width) (Tensor.Frame.compile (widthAt := Tensor.width)
      (countAt := fun k ↦ Tensor.width k * Tensor.width k) (Pivot.proposal (Tensor.Frame.Assemble.buildMatrix
        (searchAt (dimPoly+(dimPoly+Tensor.widthPoly)) (penalty P)
          (liftedAt (dimPoly+(dimPoly+Tensor.widthPoly)) (dimPoly+Planted.budget)
            (solverAt (dimPoly+Tensor.widthPoly) (dimPoly+Planted.budget) (proposalAt Tensor.widthPoly Planted.budget A)))
          (cap (dimPoly+(dimPoly+Tensor.widthPoly)) (dimPoly+Planted.budget)))))) 8)

set_option maxHeartbeats 600000 in
theorem circular {B : Polynomial ℕ} (hl : HardAt helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hc : PlanSize (rows := helpers) (planAt P A)) (hv : ValidatorSize O) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Planted.circular P A O hs (zero O hl hd)
    (compiled O hl (planAt P A) (tests O (planAt P A) hc hv))

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates
