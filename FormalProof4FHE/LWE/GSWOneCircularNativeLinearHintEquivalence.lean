import FormalProof4FHE.LWE.GSWOneCircularNativeLinearHintExperiment

/-! # One linear challenge and the original circular comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open NativeCoupled (mirror layout unwrap unfoldMask response sample common independent)
open NativeTranspose (times transposed exchange)
open NativeExtend (medium)
open Sketch (accept)
open Extrapolate (score)

/-! ## Equivalence with testing one fresh response after the paired linear hints -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)
local notation "offer" => ViewObserver k

open NativeCoupled (index)
open BoundedMoment
local notation "Mark" => Fin (publicSamples k)
local notation "Tests" => NativeCoupled.Test k
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

theorem replace_add (a : Mark) (v : Long) (u : Q) :
    Function.update v (slot k a) (v (slot k a) + u) =
      v + Pi.single (slot k a) u := by
  funext j
  by_cases h : j = slot k a <;> simp [h]

theorem reroll_mean (a : Mark) (F : Tests) (p : Pair) :
    accept (reroll k a F p) = 𝔼 u, accept (raiseAt k a u F p) := by
  simp only [Sketch.accept,reroll,raiseAt,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  symm
  refine Fintype.expect_equiv (Equiv.addLeft (p.1.2 (slot k a))) _ _ fun u ↦ ?_
  rw [Equiv.coe_addLeft,replace_add]

theorem reroll_score (a : Mark) (F : Tests) (P : ProbComp (Pair)) :
    score P (reroll k a F) = 𝔼 u, score P (raiseAt k a u F) := by
  simp only [Extrapolate.score,PartialSearch.event]
  change (expectation P fun p ↦ accept (reroll k a F p)) =
    𝔼 u, expectation P fun p ↦ accept (raiseAt k a u F p)
  simp only [reroll_mean,HelperEntropy.exchange]

theorem shared_eq (a : Mark) (F : Tests) : advantageAt k true a F = change k a F := by
  simp only [advantageAt,random_score,reroll_score,genuine_score,ite_true,change]

theorem finite (hk : 4 ≤ k) (a : Mark) (d : offer) :
    |advantageAt k true a (test k d) - NativePublic.advantageAt k a d| ≤ rate k + rate k := by
  rw [shared_eq]
  exact change_bound k hk a d

/-- The equivalence concerns the public conversion followed by stored-key circuits.
The reverse direction does not extend to arbitrary tests of the intermediate data. -/
theorem circular_iff (hl : Hard dimension) (a : NativePublic.Index) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (advantageAt i true (a i) (test i (d i)))) := by
  rw [NativePublic.circular_iff hl a]
  have he := negligible_ofReal_add rate_small rate_small
  constructor
  · intro h P d hd
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
    filter_upwards [eventually_ge_atTop 4] with i hi
    exact ENNReal.ofReal_le_ofReal
      (sub_le_iff_le_add.mp (abs_le.mp (finite i hi (a i) (d i))).2)
  intro h P d hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (h P d hd))
  filter_upwards [eventually_ge_atTop 4] with i hi
  have hx := finite i hi (a i) (d i)
  rw [abs_sub_comm] at hx
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (abs_le.mp hx).2)

end

/-! ## Rerolling one response needs no Boolean gates -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)

open NativeCoupled (index)
open BoundedMoment
local notation "Mark" => Fin (publicSamples k)
local notation "Tests" => NativeCoupled.Test k
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeCoupled (joint)
local notation "W" => width k
local notation "Wire" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.batch
  (modulus k) (dimension k) ((dimension k+1)*count k) (width k)

def signals : Signals (Pair) := joint Wire

theorem first_input : BatchSize (signals k) W Prod.fst 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inl ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inl ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

theorem second_input : BatchSize (signals k) W Prod.snd 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact Or.inr ⟨_,⟨(some i,j,u),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact Or.inr ⟨_,⟨(none,j,u),rfl⟩,rfl⟩

def overwrite (a : Mark) (u : Q) (p : Pair) : Pair :=
  ((p.1.1,Function.update p.1.2 (slot k a) u),p.2)

theorem overwrite_gates (a : Mark) (u : Q) :
    Builds (signals k) (pull (overwrite k a u) (signals k)) 0 := by
  have hx : BatchSize (signals k) W (fun p ↦ (overwrite k a u p).1) 0 := by
    constructor
    · exact (first_input k).mask
    intro j
    by_cases h : j = slot k a
    · subst j
      simp only [overwrite,Function.update_self]
      exact constant u
    simp only [overwrite,Function.update_of_ne h]
    exact (first_input k).body j
  have hy : BatchSize (signals k) W (fun p ↦ (overwrite k a u p).2) 0 := second_input k
  have hb := NativeCoupled.pair _ _ (bundle hx) (bundle hy)
  simp only [mul_zero,add_zero] at hb
  exact hb

theorem reroll_gates (a : Mark) {F : Tests} {b : ℕ} (h : Mixture (signals k) F b) :
    Mixture (signals k) (reroll k a F) b := by
  have ht := IntervalCover.Circuit.randomized ($ᵗ Q) (overwrite k a) F
    (overwrite_gates k a) h
  rw [zero_add] at ht
  exact ht

end

/-! ## Polynomial circuits for the public conversion -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "takeNoise" => ProbComp.sampleIID (count k) (fresh k)

open NativeCoupled (index)
open BoundedMoment
local notation "Pair" =>
  BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k) ×
    BatchTranscript (ZMod (modulus k)) (dimension k) ((dimension k+1)*count k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeCoupled (joint)
local notation "W" => width k
local notation "Stored" => StoredParity.Circuit.wires k

def fee := scaleCost W + 3*adder W

noncomputable def overhead : Polynomial ℕ :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let b := w*(4*w+2)
  (size+1)*rowPolynomial*w*(w*(2*b)+3*b)

theorem overhead_eval : overhead.eval k = (N+1)*M*W*fee k := by
  simp only [overhead,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval,size_eq]
  rfl

theorem combined_gates (z : Body) :
    BatchSize (signals k) W (fun p ↦ combine k p.1 p.2 z) (fee k) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i c
    simp only [combine,unfoldMask,unwrap,Matrix.add_apply,
      Matrix.of_apply,sub_eq_add_neg]
    exact (plus hq (plus hq
      (plus hq ((first_input k).mask i (index N M (none,c)))
        ((second_input k).body (index N M (some i,c))))
      (negate hq ((first_input k).body (index N M (some i,c)))))
      (constant (-(coeffs k none i c)))).budget (by unfold fee; omega)
  intro c
  exact (plus hq ((first_input k).body (index N M (none,c))) (constant (z c))).budget
    (by unfold fee; omega)

def store (z : Body) (p : Pair) := save (combine k p.1 p.2 z)

theorem store_gates (z : Body) :
    Builds (signals k) (pull (store k z) Stored) (overhead.eval k) := by
  have h : pull (store k z) Stored =
      pull (fun p : Pair ↦ combine k p.1 p.2 z) (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull HelperEntropy.signals
    rw [Set.image_image]
    simp only [store,Function.comp_def,GSWMixedStoredView.readView_storeTranscript]
  rw [h,overhead_eval]
  exact bundle (combined_gates k z)

theorem test_gates (d : offer) (P : Polynomial ℕ) (hd : Mixture Stored d (P.eval k)) :
    Mixture (signals k) (test k d) ((overhead+P).eval k) := by
  rw [Polynomial.eval_add]
  exact IntervalCover.Circuit.randomized takeNoise (store k) d (store_gates k) hd

end

/-! ## The independent case from binary LWE and a sufficient shared-key statement -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)
local notation "Long" => Fin ((dimension k+1)*count k) → ZMod (modulus k)

open NativeCoupled (index)
open BoundedMoment
local notation "Mark" => Fin (publicSamples k)
local notation "Tests" => NativeCoupled.Test k

open NativeCoupled (uniform)

theorem uniform_raise (a : Mark) (u : Q) (F : Tests) :
    uniform (offset k) (raiseAt k a u F) = uniform (offset k) F := by
  unfold uniform
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addRight (Pi.single (slot k a) u : Long)) _ _ fun _ ↦ rfl

theorem uniform_reroll (a : Mark) (F : Tests) :
    uniform (offset k) (reroll k a F) = uniform (offset k) F := by
  have h : uniform (offset k) (reroll k a F) =
      𝔼 u, uniform (offset k) (raiseAt k a u F) := by
    simp only [uniform,reroll_mean]
    symm
    iterate 4
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl fun _ _ ↦ ?_
    rw [Finset.expect_comm]
  simp only [h,uniform_raise,Finset.expect_const Finset.univ_nonempty]

def Efficient (F : ∀ i, NativeCoupled.Test i) (P : Polynomial ℕ) :=
  ∀ i, Mixture (signals i) (F i) (P.eval i)

def SecureAt (shared : Bool) (a : NativePublic.Index) :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, NativeCoupled.Test i), Efficient F P →
    negligible (fun i ↦ ENNReal.ofReal (advantageAt i shared (a i) (F i)))

theorem independent_secure (hl : Hard dimension) (a : NativePublic.Index) :
    SecureAt false a := by
  intro P F h
  have hg : Efficient (fun i ↦ reroll i (a i) (F i)) P :=
    fun i ↦ reroll_gates i _ (h i)
  have ht := NativeCoupled.public_independent hl P offset F h
  have hu := NativeCoupled.public_independent hl P offset _ hg
  refine negligible_of_le ?_ (negligible_ofReal_add ht hu)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simp only [advantageAt,random_score,genuine_score,Bool.false_eq_true,ite_false,uniform_reroll]
  rw [abs_sub_comm (independent i (offset i) (reroll i (a i) (F i)))]
  exact abs_sub_le _ _ _

theorem efficient (P : Polynomial ℕ) (d : ∀ i, ViewObserver i) (h : Small d P) :
    Efficient (fun i ↦ test i (d i)) (overhead+P) :=
  fun i ↦ test_gates i _ P (h i)

/-- Full security of the linear experiment on shared keys is sufficient.
No claim of full security of that experiment follows from the split-key case. -/
theorem sufficient (hl : Hard dimension) (a : NativePublic.Index) (h : SecureAt true a) :
    Circular := by
  rw [circular_iff hl a]
  exact fun P d hd ↦ h _ _ (efficient P d hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeLinearHint
