import FormalProof4FHE.LWE.GSWOneCircularIncidentTagsSecurity

/-! # Conditional variance under an exact one-column refresh -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnVariance
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table signals)

open FirstParity (given)
open TableParity (Tags)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)

open ExtraSample (inputs)

open ExtraCircuit (deviation joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open RepeatedTests (both accept_both)

/-! ## Refreshing one column without changing its phase -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "step" l:arg => (2:ZMod (modulus k))^l

variable (h : ZMod (modulus k))
local notation "step" a:arg y:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y)
local notation "byKey" s:arg a:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n)
  a (binaryEmbed s ⬝ᵥ a))

theorem add (a b : V) (x y : R) :
    embed a x + embed b y = embed (a+b) (x+y) := by
  refine Prod.ext ?_ ?_
  · ext i j
    by_cases e : j = c <;> simp [put,e,updateCol_ne]
  funext j
  by_cases e : j = c <;> simp [put,e]

theorem compatible (s : Ks) (a : V) :
    (byKey s a).2 = binaryEmbed s ᵥ* (byKey s a).1 := by
  have ht := ExtraSample.phase (d := d) c s a (form s a)
  rw [sub_self,Pi.single_zero,sub_eq_zero] at ht
  simp only [Prod.smul_fst,Prod.smul_snd,vecMul_smul,ht]

theorem refresh (s : Ks) (a : V) (G : Tr → ℝ) :
    expectation (atKey s) (fun X ↦ G (X+byKey s a)) = expectation (atKey s) G := by
  rw [SampleHash.at_secret,SampleHash.at_secret]
  refine congrArg (expectation errs) (funext fun f ↦ ?_)
  refine Fintype.expect_equiv (Equiv.addRight (byKey s a).1) _ _ fun A ↦ congrArg G ?_
  refine Prod.ext rfl ?_
  simp only [draw,Prod.snd_add,Equiv.coe_addRight,vecMul_add,compatible]
  abel

noncomputable def clean (s : Ks) (F : Test) (X : Tr) :=
  𝔼 a : V, accept (F (X + byKey s a))

noncomputable def free (F : Test) (X : Tr) :=
  𝔼 a : V, 𝔼 y : R, accept (F (X + step a y))

noncomputable def delta (s : Ks) (F : Test) (X : Tr) := clean c h s F X - free c h F X

theorem clean_shift (s : Ks) (F : Test) (X : Tr) (a : V) :
    clean c h s F (X + byKey s a) = clean c h s F X := by
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun b ↦ ?_
  rw [add_assoc,← smul_add,add,← dotProduct_add]
  rfl

theorem free_shift (F : Test) (X : Tr) (a : V) (x : R) :
    free c h F (X + step a x) = free c h F X := by
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun b ↦ ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
  rw [add_assoc,← smul_add,add]
  rfl

theorem delta_shift (s : Ks) (F : Test) (X : Tr) (a : V) :
    delta c h s F (X + byKey s a) = delta c h s F X := by
  rw [delta,clean_shift,free_shift,delta]

end

/-! ## Conditional second moment of a refreshed column -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "embed" a:arg y:arg => put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y
local notation "form" s:arg a:arg => binaryEmbed s ⬝ᵥ a
local notation "step" l:arg => (2:ZMod (modulus k))^l

variable (h : ZMod (modulus k))
local notation "step" a:arg y:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y)
local notation "byKey" s:arg a:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n)
  a (binaryEmbed s ⬝ᵥ a))

theorem orbit (s : Ks) (G : Tr → ℝ) :
    expectation (atKey s) (fun X ↦ 𝔼 a : V, G (X+byKey s a)) =
      expectation (atKey s) G := by
  simp only [HelperEntropy.exchange,refresh,Finset.expect_const Finset.univ_nonempty]

theorem average (s : Ks) (G : Tr → ℝ)
    (ht : ∀ X (a : V), G (X+byKey s a) = G X) (F : Test) :
    expectation (atKey s) (fun X ↦ accept (F X) * G X) =
      expectation (atKey s) (fun X ↦ clean c h s F X * G X) := by
  rw [← orbit χ Z c h s (fun X ↦ accept (F X) * G X)]
  simp only [ht,clean,Finset.expect_mul]

def coupled (G F : Test) : Joint :=
  both (fun P ↦ G P.1) (fun P ↦ F (P.1+h • P.2))

def randomize (F : Test) : Test :=
  Color.mix fun a : V ↦ Color.mix fun y : R ↦ fun X ↦ F (X+step a y)

theorem random (F : Test) (X : Tr) : accept (randomize c h F X) = free c h F X := by
  simp only [randomize,free,Color.mix,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

noncomputable def diff (D : Joint) :=
  accept (ExtraSample.addSample χ Z c true D) - accept (ExtraSample.addSample χ Z c false D)

theorem test (G F : Test) :
    diff χ Z c (coupled h G F) =
      𝔼 s, expectation (atKey s) (fun X ↦ accept (G X) * delta c h s F X) := by
  have he (b : Bool) :
      accept (ExtraSample.addSample χ Z c b (coupled h G F)) =
        𝔼 s : Ks, expectation (atKey s) (fun X ↦
          𝔼 a : V, 𝔼 y : R, accept (coupled h G F
            (X,embed a (if b then form s a else y)))) := by
    simp only [ExtraSample.addSample,Sketch.accept,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [diff,he,he]
  simp only [coupled,accept_both,ite_true,Bool.false_eq_true,ite_false,
    Finset.expect_const Finset.univ_nonempty,delta,clean,free,mul_sub,Finset.mul_expect,
    SquaredBias.expectation_sub,Finset.expect_sub_distrib]

noncomputable def energy (F : Test) :=
  𝔼 s, expectation (atKey s) (fun X ↦ delta c h s F X ^ 2)

theorem identity (F : Test) :
    energy χ Z c h F = diff χ Z c (coupled h F F) -
      diff χ Z c (coupled h (randomize c h F) F) := by
  rw [test,test,← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [average χ Z c h s (delta c h s F) (delta_shift c h s F) F,
    ← SquaredBias.expectation_sub]
  refine congrArg (expectation (atKey s)) (funext fun X ↦ ?_)
  rw [random,← sub_mul,sq]
  rfl

noncomputable def deviation (F : Test) :=
  𝔼 s, expectation (atKey s) (fun X ↦ |delta c h s F X|)

theorem square_le (F : Test) : (deviation χ Z c h F)^2 ≤ energy χ Z c h F := by
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simpa only [sq_abs] using NativeOrbit.mean_square (atKey s) (fun X ↦ |delta c h s F X|)

end

/-! ## Two efficient joint tests for the conditional variance -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "pairSig" => inputs k d n
local notation "step" l:arg => (2:ZMod (modulus k))^l
local notation "unitCost" => scaleCost (width k) + adder (width k)

variable (h : ZMod (modulus k))
local notation "step" a:arg y:arg => (h • put c (0 : BatchTranscript (ZMod (modulus k)) d n) a y)

theorem sum : BatchSize pairSig W (fun P ↦ P.1 + h • P.2) unitCost := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    exact (plus hq (ExtraSample.left.mask i j) (times hq (ExtraSample.right.mask i j) h)).budget
      (by unfold scaleCost; omega)
  intro j
  exact (plus hq (ExtraSample.left.body j) (times hq (ExtraSample.right.body j) h)).budget
    (by unfold scaleCost; omega)

theorem random_fit {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (randomize c h F) (price+a) := by
  apply JointCompression.mixture ($ᵗ V)
    (D := fun u ↦ Color.mix fun y : R ↦ fun X ↦ F (X+step u y))
  intro u
  exact JointCompression.mixture ($ᵗ R) (D := fun y ↦ fun X ↦ F (X+step u y))
    (fun _ ↦ ResponsePad.insert_cost _ hf)

theorem fit {a b : ℕ} {G F : Test} (hg : Mixture S G b) (hf : Mixture S F a) :
    Mixture pairSig (coupled h G F) (b+(price+a)+1) := by
  have ht := NativeCoupled.compose _ (bundle ExtraSample.left) hg
  simp only [mul_zero,zero_add] at ht
  exact RepeatedTests.joint ht (NativeCoupled.compose _ (bundle (sum h)) hf)

theorem bound {a b : ℕ} {ε : ℝ} (ha : price+a+(price+a)+1 ≤ b)
    (hp : ∀ D : Joint, Mixture pairSig D b → ExtraSample.gap χ Z c D ≤ ε)
    (F : Test) (hf : Mixture S F a) :
    deviation χ Z c h F ≤ Real.sqrt (ε + ε) := by
  have hg (G : Test) (hG : Mixture S G (price+a)) : |diff χ Z c (coupled h G F)| ≤ ε :=
    hp _ (TableMoment.grow (fit h hG hf) ha)
  apply Real.le_sqrt_of_sq_le
  refine (square_le χ Z c h F).trans ?_
  rw [identity]
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add (hg F (TableMoment.grow hf (by omega))) (hg _ (random_fit c h hf))))

end

/-! ## Uniformity of one column conditionally on the rest -/

section
local notation "χ" i:arg => narrow (FreeSet.index i)
local notation "R" i:arg => ZMod (modulus (FreeSet.index i))
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "prodTags" => IntervalOrdinary.correction

def Private (Z : Tags) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ (c : Cols i) (h : R i) (F : Table i → ProbComp Bool),
      Mixture (signals i) F (P.eval i) → deviation (χ i) (Z i) c h F ≤ δ i

theorem secure {Z : Tags} (hp : ExtraPrivacy.Strong Z) : Private Z := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hp (FirstMask.budget P)
  have hs : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (δ i + δ i))) := by
    refine TableMoment.root (fun _ ↦ Real.sqrt_nonneg _) ?_ (negligible_ofReal_add hd hd)
    filter_upwards [ht] with i hi
    exact (Real.sq_sqrt (add_nonneg hi.1 hi.1)).le
  refine ⟨_,hs,?_⟩
  filter_upwards [ht] with i hi
  refine ⟨Real.sqrt_nonneg _,fun c h F hf ↦ bound _ _ c h
    (b := (FirstMask.budget P).eval i) ?_ ?_ F hf⟩
  · have hg := FirstMask.bound i P
    unfold FirstMask.gates at hg
    omega
  exact fun D hD ↦ (ExtraCircuit.control _ _ c D).trans (hi.2 c D hD).1

theorem ordinary (hl : regular) : Private 0 := secure (ExtraPrivacy.ordinary hl)

theorem triangle (hp : IntervalTriangle.Private) : Private prodTags :=
  secure (ExtraPrivacy.triangle.mp hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnVariance
