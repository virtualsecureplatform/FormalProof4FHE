import FormalProof4FHE.LWE.GSWOneCircularRandomPhaseGate

/-! # Full security from a homomorphic high digit of a uniform row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RandomCircuit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open RandomPhase (masked Part run select risk)
open RefreshStep (Near liftBit)
open Finset
open UniversalShuffle (integrate)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)

/-! ## Rewiring two columns and adding one public offset -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)

variable {v : ℕ} [NeZero v]
local notation "Down" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2) →
  (Fin (aux k) → ZMod v) × ZMod v

variable {l : ℕ}
local notation "L" => batch v (aux k) (Nat.choose (aux k) 2) l
local notation "Mod" => ZMod v
local notation "First" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2) → ZMod v

omit [NeZero v] in
theorem selected (hv : v = 2^l) (c : Part) {f g : First}
    (hf : Has L l f 0) (hg : Has L l g 0) :
    Has L l (fun X ↦ select c (f X) (g X)) (adder l) := by
  cases c
  · exact hf.budget (Nat.zero_le _)
  · exact hg.budget (Nat.zero_le _)
  simpa only [zero_add] using! plus hv hf hg

omit [NeZero v] in
theorem arguments (hv : v = 2^l) (a b : Col) (c : Part) (r : Mod) :
    BatchSize L l (RandomPhase.input a b c r) (2*adder l) := by
  have ht : BatchSize L l (fun X ↦ X) 0 := input
  constructor
  · intro i j
    by_cases hb : j = b
    · simpa only [RandomPhase.input,masked,Matrix.of_apply,hb,↓reduceIte] using!
        (constant (S := L) («w» := l) (0:Mod)).budget (Nat.zero_le (2*adder l))
    by_cases ha : j = a
    · simpa only [RandomPhase.input,masked,Matrix.of_apply,ite_eq_right hb,RandomPhase.change,
        ite_eq_left ha] using! (selected k hv c (ht.mask i a) (ht.mask i b)).budget
          (show adder l ≤ 2*adder l by omega)
    simpa only [RandomPhase.input,masked,Matrix.of_apply,ite_eq_right hb,RandomPhase.change,
      ite_eq_right ha] using! (ht.mask i j).budget (Nat.zero_le (2*adder l))
  intro j
  by_cases ha : j = a
  · simpa only [RandomPhase.input,ite_eq_left ha,add_zero,two_mul] using!
      plus hv (selected k hv c (ht.body a) (ht.body b)) (constant r)
  by_cases hb : j = b
  · simpa only [RandomPhase.input,ite_eq_right ha,ite_eq_left hb] using!
      (constant (S := L) («w» := l) (0:Mod)).budget (Nat.zero_le (2*adder l))
  simpa only [RandomPhase.input,ite_eq_right ha,ite_eq_right hb] using!
    (ht.body j).budget (Nat.zero_le (2*adder l))

theorem monotone (hl : l ≤ w) : adder l ≤ adder w ∧ scaleCost l ≤ scaleCost w := by
  unfold scaleCost adder
  constructor <;> gcongr

omit [NeZero v] in
theorem apply_to (hv : v = 2^l) (hl : l ≤ w) (a b : Col) (c : Part) (r : Mod)
    (P : Polynomial ℕ) {f : First} (hf : Has L l f (P.eval k)) :
    Has L l (fun X ↦ f (RandomPhase.input a b c r X)) (2*(BinaryGate.work P).eval k) := by
  have hs := (bundle (arguments k hv a b c r)).series (hf.subst (RandomPhase.input a b c r))
  have ht : (d+1)*n*l*(2*adder l)+P.eval k ≤ 2*(BinaryGate.work P).eval k := by
    have hx := Nat.mul_le_mul (Nat.mul_le_mul_left ((d+1)*n) hl) (monotone k hl).1
    have hb := BinaryGate.budget k P
    nlinarith only [hx,hb,Nat.zero_le (P.eval k),Nat.zero_le (adder w),Nat.zero_le (scaleCost w)]
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! hs.budget ht

noncomputable def fee (P : Polynomial ℕ) := 9 * BinaryGate.work P

theorem combine (hv : v = 2^l) (hl : l ≤ w) (a b : Col) (r z : Mod)
    (P : Polynomial ℕ) {f : First} (hf : Has L l f (P.eval k)) :
    Has L l (fun X ↦ z - f (RandomPhase.input a b .left r X) -
      f (RandomPhase.input a b .right r X) + f (RandomPhase.input a b .both r X))
      ((fee P).eval k) := by
  have ht := fun c ↦ apply_to k hv hl a b c r P hf
  have h₁ := plus hv (constant z) (negate hv (ht .left))
  have h₂ := plus hv h₁ (negate hv (ht .right))
  simp only [sub_eq_add_neg]
  refine (plus hv h₂ (ht .both)).budget ?_
  have h₃ := BinaryGate.budget k P
  obtain ⟨ha,hb⟩ := monotone k hl
  rw [fee,Polynomial.eval_mul,Polynomial.eval_ofNat]
  omega

theorem size (hv : v = 2^l) (hl : l ≤ w) (a b : Col) (r : Mod)
    (P : Polynomial ℕ) {V : Down} (hc : RoundGate.Size k l V (P.eval k)) :
    RoundGate.Size k l (run a b r V) ((fee P).eval k) := by
  constructor
  · intro i
    simpa only [RandomPhase.run,RandomPhase.merge,Prod.fst_add,Prod.fst_sub,Pi.add_apply,
      Pi.sub_apply,Pi.zero_apply] using!
        combine k hv hl a b r 0 P (f := fun X ↦ (V X).1 i) (hc.1 i)
  simpa only [RandomPhase.run,RandomPhase.merge,Prod.snd_add,Prod.snd_sub] using!
    combine k hv hl a b r (liftBit v true) P (f := fun X ↦ (V X).2) hc.2

end

/-! ## The ordinary helper errors stay inside the decision interval -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "mag" => LatticeCrypto.centeredRepr

variable {v : ℕ} [NeZero v]
local notation "Down" => BatchTranscript (ZMod v) (aux k) (Nat.choose (aux k) 2) →
  (Fin (aux k) → ZMod v) × ZMod v
local notation "Measured" => Fin (Nat.choose (aux k) 2) → ZMod v

variable {l : ℕ}
local notation "Mod" => ZMod v

theorem supported (u : ℕ) [NeZero u] (f : Measured)
    (hf : f ∈ support (ProbComp.sampleIID n (DigitRound.error d u v))) (i : Col) :
    (mag (f i)).natAbs ≤ d/2 + 2 := by
  have h := TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i
  simp only [DigitRound.error,support_bind,support_pure,Set.mem_iUnion,Set.mem_singleton_iff] at h
  obtain ⟨x,_,a,_,he⟩ := h
  rw [he]
  exact DigitRound.magnitude _ _

theorem tolerance (a b : Col) {e r : ℕ} (hr : e ≤ r) (V : Down)
    (μ : ProbComp (Fin (Nat.choose d 2) → Mod)) :
    RandomPhase.failure a b r V μ ≤ RandomPhase.failure a b e V μ := by
  unfold RandomPhase.failure
  refine expect_le_expect fun s _ ↦ expect_le_expect fun z _ ↦ integrate _ fun X ↦ ?_
  unfold RandomPhase.gateLoss
  by_cases h : Near s (V X) (liftBit v (FreshNand.nand z)) e
  · have hh : Near s (V X) (liftBit v (FreshNand.nand z)) r := Nat.le_trans h hr
    simp only [ite_eq_left h,ite_eq_left hh,le_refl]
  rw [ite_eq_right h]
  split <;> norm_num

theorem bounds (hr : 16 ≤ rounds k) (j : ℕ) (hj : j ≤ w/3/3) :
    24 ≤ d ∧ ∃ h : ℕ, 2^(w-j) = 8*h ∧ d/2+2 ≤ h/2 := by
  have hl := (GateGrowth.span_large k hr).1
  have hw : 65536*rounds k ≤ w :=
    (Nat.mul_le_mul_right _ hl).trans (FreeSet.below k)
  have hd : 24 ≤ d := Nat.le_trans (by omega : 24 ≤ 2*rounds k)
    (Nat.le_mul_of_pos_right _ (by omega : 0 < w))
  have he : d*2 ≤ 2^(w-j-3) := by
    refine (Nat.mul_le_mul_right _ (GateGrowth.dimension_bound k hr).2.le).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hd,2^(w-j-3),?_,by omega⟩
  rw [show 8 = 2^3 by decide,← pow_add,show 3+(w-j-3) = w-j by omega]

end

/-! ## The full stored game from the high digit of one independent uniform row -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

def Accurate (c m : ℕ) :=
  ∀ j ≤ w/3/3, ∃ (a b : Col) (V : BatchTranscript (ZMod (2^(w-j))) d n →
    (I → ZMod (2^(w-j))) × ZMod (2^(w-j))), a ≠ b ∧ RoundGate.Size k (w-j) V m ∧
    (d:ℝ)^7 * risk a b (d^c) V (ProbComp.sampleIID n
      (DigitRound.error d (2^j) (2^(w-j)))) ≤ 1

theorem sufficient (hr : 16 ≤ rounds k) (P : Polynomial ℕ) (c : ℕ)
    (hg : Accurate k c (P.eval k)) :
    RoundSecurity.Accurate k (c+1) ((fee P).eval k) := by
  intro j hj
  obtain ⟨a,b,V,hab,hv,he⟩ := hg j hj
  obtain ⟨hd,h,hq,hh⟩ := bounds k hr j hj
  let μ := ProbComp.sampleIID n (DigitRound.error d (2^j) (2^(w-j)))
  obtain ⟨r,hr'⟩ := RandomPhase.gate hq a b hab (d^c) V μ fun f hf i ↦
    (supported k (2^j) f hf i).trans hh
  refine ⟨a,b,_,hab,size k rfl (Nat.sub_le _ _) a b r P hv,?_⟩
  have ht : 3*d^c ≤ d^(c+1) := by
    rw [pow_succ' d c]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm := (tolerance k a b ht _ μ).trans hr'
  change (d:ℝ)^6 * RandomPhase.failure a b (d^(c+1)) (run a b r V) μ ≤ 1
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  have hn : 0 ≤ risk a b (d^c) V μ := by
    unfold RandomPhase.risk
    refine Finset.expect_nonneg fun s _ ↦ ?_
    rw [← expectation_const μ 0]
    exact integrate μ fun _ ↦ Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg
      fun _ _ ↦ RandomPhase.nonneg _ _ _ _ _
  have hx : (24:ℝ) ≤ d := by exact_mod_cast hd
  have hy := mul_le_mul_of_nonneg_right hx (mul_nonneg (show 0 ≤ (d:ℝ)^6 by positivity) hn)
  change (d:ℝ)^7 * risk a b (d^c) V μ ≤ 1 at he
  linarith only [hy,he]

end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (c : ℕ) (h : ∀ᶠ k in atTop, Accurate k c (P.eval k)) :
    Operational.Reusable noise ∧ Full := by
  apply RoundSecurity.family hl (fee P) (c+1)
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop 16),h]
    with k hr hh using sufficient k hr P c hh

end FormalProof4FHE.LWE.GSWOneCircular.RandomCircuit
