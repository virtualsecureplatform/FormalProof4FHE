import FormalProof4FHE.LWE.GSWOneCircularPolynomialGapParameters

/-! # One-circular security of the stored GSW key against binary polynomial tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PolynomialStored
open Finset

open MajorityBasis (Degree)
open MajorityTransfer (Fits)
open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Extrapolate (score)
open NativePublic (run)
open MaskCharacter (rows)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers)
open PolynomialBatch (field Reads)

/-! ## Fixing the coins of randomized binary polynomial tests -/

section
variable {X : Type} {S : Signals X} {d : ℕ}

def inputs (S : Signals X) : Set (X → ZMod 2) :=
  {p | ∃ f ∈ S, p = field ∘ f}

def Exact (S : Signals X) (d : ℕ) (f : X → Bool) : Prop :=
  Degree (inputs S) d (field ∘ f)

def lottery (C : (X → Bool) → Prop) (D : X → ProbComp Bool) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → X → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, C (f i)) ∧
    ∀ x, Sketch.accept (D x) = ∑ i, p i * Sketch.accept (pure (f i x))

theorem single {C : (X → Bool) → Prop} {f : X → Bool} (hf : C f) :
    lottery C (fun x ↦ pure (f x)) :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,by simp,fun _ ↦ hf,by simp⟩

theorem coins {C : (X → Bool) → Prop} {I : Type} [Fintype I] (T : ProbComp I)
    (f : I → X → Bool) (hf : ∀ i, C (f i)) :
    lottery C (fun x ↦ T >>= fun i ↦ pure (f i x)) :=
  ⟨I,inferInstance,fun i ↦ Pr[= i | T].toReal,f,fun _ ↦ ENNReal.toReal_nonneg,
    Tangent.Clique.Direct.Reorder.Block.Fixed.total T,hf,
    fun x ↦ Tangent.Clique.Direct.Reorder.Block.Fixed.expand T (fun i ↦ pure (f i x))⟩

theorem best [Fintype X] {C : (X → Bool) → Prop} {D : X → ProbComp Bool}
    (h : lottery C D) (P Q : ProbComp X) :
    ∃ f, C f ∧ |score P D - score Q D| ≤
      |score P (fun x ↦ pure (f x)) - score Q (fun x ↦ pure (f x))| := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := h
  let F (i : I) (x : X) := (pure (f i x) : ProbComp Bool)
  obtain ⟨i,hi⟩ := NativeHints.best p hp ht (fun j ↦ |score P (F j) - score Q (F j)|)
  refine ⟨f i,hf i,le_trans ?_ hi⟩
  have hs (T : ProbComp X) : score T D = ∑ i, p i * score T (F i) := Sketch.linear T D p F he
  rw [hs,hs,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ ↦ by rw [← mul_sub,abs_mul,abs_of_nonneg (hp j)]

end

/-! ## Pulling polynomials back through storage of the GSW key -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "M" => count k
local notation "Q" => modulus k
local notation "W" => (K ^ 2)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "view" => StoredView (native k) (dimension k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k

theorem read_bit {f : view → ZMod 2} (hf : f ∈ inputs wire) :
    (fun X : Obs ↦ f (save X)) ∈ rows Q N M := by
  obtain ⟨_,⟨_,⟨⟨j,c,b⟩,rfl⟩,rfl⟩,rfl⟩ := hf
  simp only [Function.comp_def,readView_storeTranscript]
  cases j with
  | none => exact Or.inl ⟨fun y ↦ field ((word W (y c)).getLsbD b),rfl⟩
  | some i => exact Or.inr ⟨i,fun y _ ↦ field ((word W (y c)).getLsbD b),rfl⟩

theorem pull {f : view → Bool} {d : ℕ} (hf : Exact wire d f) :
    Reads d (fun X : Obs ↦ f (save X)) :=
  MajorityBasis.subst hf save (fun _ h ↦ .var (read_bit k h))

def fixed (χ : ProbComp (ZMod Q)) (Z : Move) (s : Ks) : ProbComp (view) :=
  (fun X ↦ save (X+Z s)) <$> Tangent.Twin.fixed χ M s

theorem fixed_score (χ : ProbComp (ZMod Q)) (Z : Move) (s : Ks) (D : offer) :
    score (fixed k χ Z s) D = law k χ Z s D := by
  simp only [score,fixed,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    law,run,liftObserver]

end

/-! ## Comparisons for tests with coins and access to the binary secret -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "Q" => modulus k
local notation "W" => (K ^ 2)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "view" => StoredView (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" r:arg => UniformInterval.sample (modulus k) r (retries k)

variable (r : ℕ) {d : ℕ}

theorem between (hk : 80 ≤ k) (hd : Fits d (K/128))
    (Y Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Exact wire d) (D s)) :
    (𝔼 s, |law k (µ r) Y s (D s) - law k (µ r) Z s (D s)|) ≤ PolynomialGap.charge k r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose f hf he using fun s ↦ best (h s) (fixed k (µ r) Y s) (fixed k (µ r) Z s)
  simp only [fixed_score] at he
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  exact PolynomialBatch.between r (retries k) (show Q = 2^W by unfold modulus; rfl)
    (PolynomialGap.width_le k hk) (PolynomialGap.enough k) hd Y Z _ (fun s ↦ pull k (hf s))

theorem uniform (hk : 80 ≤ k) (hd : Fits d (K/128))
    (Z : Move) (D : Ks → offer) (h : ∀ s, lottery (Exact wire d) (D s)) :
    (𝔼 s, |law k (µ r) Z s (D s) - score fair (D s)|) ≤ PolynomialGap.charge k r := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  choose f hf he using fun s ↦ best (h s) (fixed k (µ r) Z s) fair
  simp only [fixed_score] at he
  refine (expect_le_expect fun s _ ↦ he s).trans ?_
  simp only [NativePublic.ideal_eq]
  exact PolynomialBatch.uniform r (retries k) (show Q = 2^W by unfold modulus; rfl)
    (PolynomialGap.width_le k hk) (PolynomialGap.enough k) hd Z _ (fun s ↦ pull k (hf s))

theorem advantage_le (hk : 80 ≤ k) (hd : Fits d (K/128))
    (D : offer) (h : lottery (Exact wire d) D) :
    advantage g N pub (µ r) D ≤ PolynomialGap.charge k r := by
  change |score (GSWOneCircular.real g N pub (µ r)) D -
    score (GSWOneCircular.zero g N pub (µ r)) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (between k r hk hd mark 0 (fun _ ↦ D) (fun _ ↦ h))

end

/-! ## One-circular security and reusable correctness for bounded binary degree -/

section

def Allowed (D : Observers) : Prop :=
  ∀ᶠ i in atTop, ∃ d, Fits d ((i+1)/128) ∧
    lottery (Exact (wires i) d) (D i)

theorem secure {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (D : Observers) (h : Allowed D) :
    DigitSlice.Secure (fun i ↦ UniformInterval.sample (modulus i) (r i) (retries i)) D := by
  refine negligible_of_eventuallyLE ?_ (PolynomialGap.small hr)
  filter_upwards [eventually_ge_atTop 80,h] with i hi he
  obtain ⟨d,hd,hD⟩ := he
  exact ENNReal.ofReal_le_ofReal (advantage_le i (r i) hi hd _ hD)

theorem informed {r : ℕ → ℕ} (hr : ∀ᶠ i in atTop, radius i ≤ r i)
    (D : ∀ i, Bits (dimension i) → ViewObserver i)
    (h : ∀ᶠ i in atTop, ∃ d, Fits d ((i+1)/128) ∧
      ∀ s, lottery (Exact (wires i) d) (D i s))
    (Z : ∀ i, Bits (dimension i) → HelperEntropy.Observation i) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, |law i
      (UniformInterval.sample (modulus i) (r i) (retries i)) (Z i) s (D i s) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (D i s)|)) := by
  refine negligible_of_eventuallyLE ?_ (PolynomialGap.small hr)
  filter_upwards [eventually_ge_atTop 80,h] with i hi he
  obtain ⟨d,hd,hD⟩ := he
  exact ENNReal.ofReal_le_ofReal (uniform i (r i) hi hd _ _ hD)

theorem native_large (i : ℕ) : radius i ≤ wideRadius i :=
  Nat.le_mul_of_pos_left _ (show 0 < weight i by unfold weight; positivity)

theorem original : Operational.Reusable fresh ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure fresh D :=
  ⟨Operational.native_correct,secure (Eventually.of_forall native_large)⟩

theorem family : Operational.Reusable IntervalCover.noise ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure IntervalCover.noise D :=
  ⟨Operational.interval_correct,secure PolynomialGap.large⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PolynomialStored
