import FormalProof4FHE.LWE.GSWOneCircularFirstSampleRestore

/-! # An independent ordinary sample and the remaining product columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstSample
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
open IntervalTriangle (Table signals)
open Sketch (accept)

open FirstMask (draw)

open FirstParity (given)
open Tangent.Clique.Direct.Square (mix_score)

open FirstMask (draw)

/-! ## Charging restoration and row averaging to the table circuit -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "fee" a:arg => FirstMask.gates d n (width k) a
variable (i : Fin d)
local notation "cost" => scaleCost (width k) + adder (width k)

theorem price : adder W ≤ scaleCost W :=
  (show adder W ≤ 2 * adder W by omega).trans
    (Nat.le_mul_of_pos_left _ (by unfold width scale; positivity))

theorem size (C : As) : BatchSize S W (restore i C) (cost) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro x y
    simp only [restore,sub_eq_add_neg]
    exact (plus hq (input.mask x y) (constant (-C x y))).budget (by omega)
  intro y
  simp only [restore,Pi.add_apply,sub_eq_add_neg]
  have ht := price (k := k)
  exact (plus hq (input.body y) (plus hq (input.mask i y) (constant (-C i y)))).budget (by omega)

theorem grow {a : ℕ} {F : Test} (hf : Mixture S F (FirstMask.price d n W + a)) :
    Mixture S F (fee a) := by
  obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := hf
  exact ⟨I,hI,p,f,hp,ht,fun j ↦ (hs j).budget (by unfold FirstMask.gates; omega),he⟩

theorem view_cost {a : ℕ} {F : Test} (C : As) (hf : Mixture S F a) :
    Mixture S (view i C F) (fee a) := by
  refine grow (JointCompression.mixture ($ᵗ Bool)
    (D := fun b ↦ if b then F ∘ restore i C else F) ?_)
  intro b
  cases b
  · obtain ⟨I,hI,p,f,hp,ht,hs,he⟩ := hf
    exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hs t).budget (Nat.le_add_left _ _),he⟩
  exact NativeCoupled.compose _ (bundle (size i C)) hf

theorem average_cost {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (average i F) (fee a) := by
  let h := fun y : Ys ↦ fun X ↦ F (X + FirstParity.bump y (pick i) 0 0)
  exact grow (JointCompression.mixture ($ᵗ Ys) (D := h)
    (fun y ↦ NativeCoupled.compose _ (bundle (FirstMask.plus_size
      (FirstParity.bump y (pick i) 0 0))) hf))

theorem unshifted (χ : ProbComp R) (Z : Tag) (F : Test) :
    |score (sample i χ Z) F - score ideal F| =
      2 * TableParity.dist χ Z (average i F) := by
  have he : score ideal (average i F) = score ideal F := by
    simp only [average,mix_score,TableParity.translated,Finset.expect_const Finset.univ_nonempty]
  rw [TableParity.dist,he,half]
  conv_rhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul]
  congr 1
  ring

end

/-! ## Sampling an ordinary LWE response after the other columns -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (i : Fin d)

variable (c : Fin n)

def exchange (p : (As) × (V)) : (As) × (V) :=
  (p.1.updateCol c p.2,fun a ↦ p.1 a c)

theorem undo : Function.Involutive (exchange (d := d) (k := k) c) := by
  intro p
  refine Prod.ext ?_ (funext fun a ↦ updateCol_self)
  ext a j
  by_cases h : j = c <;> simp [exchange,h]

theorem refresh (F : As → ℝ) :
    (𝔼 A : As, 𝔼 a : V, F (A.updateCol c a)) = 𝔼 A, F A := by
  have he : (𝔼 p, F (exchange c p).1) = 𝔼 p : (As) × (V), F p.1 :=
    Fintype.expect_equiv ((undo c).toPerm _) _ _ fun _ ↦ rfl
  simpa only [NativePad.avg_prod,Finset.expect_const Finset.univ_nonempty,exchange] using he

def put (X : Tr) (a : V) (y : R) : Tr :=
  (X.1.updateCol c a,Function.update X.2 c y)

def cut (X : Tr) := put c X 0 0

theorem replace (s : Ks) (Z : Tag) (hz : Z s c = 0) (f : Ys) (A : As) (a : V) (e : R) :
    put c (cut c (draw s (f+Z s) A)) a (binaryEmbed s ⬝ᵥ a + e) =
      draw s (Function.update f c e + Z s) (A.updateCol c a) := by
  refine Prod.ext ?_ (funext fun j ↦ ?_)
  · ext u t
    by_cases h : t = c <;> simp [put,cut,draw,h,updateCol_ne]
  by_cases h : j = c <;> simp [put,cut,draw,h,hz,vecMul,updateCol_ne]

def next (χ : ProbComp R) (s : Ks) (F : Test) (X : Tr) : ProbComp Bool := do
  let a ← $ᵗ V
  let e ← χ
  F (put c X a (binaryEmbed s ⬝ᵥ a + e))

theorem held (χ : ProbComp R) (s : Ks) (Z : Tag) (hz : Z s c = 0) (F : Test) :
    score (given χ Z s) (next c χ s F ∘ cut c) = score (given χ Z s) F := by
  rw [TableParity.fixed_score,TableParity.fixed_score]
  simp only [Function.comp_apply,next,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,replace c s Z hz]
  simp only [HelperEntropy.exchange (ProbComp.sampleIID n χ)]
  have he (A : As) (a : V) :=
    NativeHold.refresh_error χ c (fun f ↦ Pr[= true | F (draw s (f+Z s) (A.updateCol c a))].toReal)
  simp_rw [he]
  exact refresh c (fun A ↦ expectation _ fun f ↦ Pr[= true | F (draw s (f+Z s) A)].toReal)

def delayed (χ : ProbComp R) (Z : Tag) (F : Test) : ProbComp Bool := do
  let s ← $ᵗ Ks
  let X ← given χ Z (off i s)
  next c χ (off i s) F (cut c X)

theorem independent (χ : ProbComp R) (Z : Tag) (hz : ∀ s, Z (off i s) c = 0) (F : Test) :
    accept (delayed i c χ Z F) = score (sample i χ Z) F := by
  rw [conditional,Sketch.accept,delayed,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun s _ ↦ held c χ _ Z (hz s) F

end

/-! ## One new ordinary sample after the quadratic side table -/

section
variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "D" => Fin (aux k)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "Test" => Table k → ProbComp Bool
local notation "offer" => ViewObserver k
local notation "E₀" => Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k)
local notation "Y" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "key" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k
local notation "χ" => narrow (FreeSet.index k)
local notation "α" => (2:ZMod (modulus (FreeSet.index k)))^
  (width (FreeSet.index k) - width (FreeSet.index k)/3)
local notation "capped" i:arg => sample i (narrow (FreeSet.index k)) (IntervalOrdinary.correction k)

def pulse (c : ix) : Y := Pi.single c α

noncomputable def reader (i : D) (F : Test) :=
  view i (Classical.choose (FirstMask.translation (k := J) i b)) F

noncomputable def bias (i : D) (c : ix) (F : Test) :=
  gap (capped i) (pulse k c) F

theorem zero_entry {i : D} (hi : i.val = 0) {c : ix} (hc : c.val = 0) (s : key) :
    Z (off i s) c = 0 := by
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers c
  have hx : x = i := by
    apply Fin.ext
    change y.val.choose 2 + x.val = 0 at hc
    omega
  subst x
  simp [IntervalOrdinary.entry,binaryEmbed,at_off]

theorem products {x y : D} (hxy : x < y) (i : D) (s : key) :
    Z (off i s) (Triangle.rank x y hxy) =
      if x = i ∨ y = i then 0 else -(α * binaryEmbed s x * binaryEmbed s y) := by
  rw [IntervalOrdinary.entry]
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx,hy,binaryEmbed,off]

theorem fresh {i : D} (hi : i.val = 0) {c : ix} (hc : c.val = 0) (F : Test) :
    bias k i c F =
      |accept (delayed i c χ Z F) -
        accept (delayed i c χ Z (fun X ↦ F (X+(0,pulse k c))))| := by
  rw [bias,gap,independent i c χ Z (zero_entry k hi hc),independent i c χ Z (zero_entry k hi hc)]

theorem exact_gap (i : D) (c : ix) (F : Test) :
    bias k i c (reader k i F) = FirstPair.gap k c F :=
  law i χ (Classical.choose_spec (FirstMask.translation (k := J) i b)) (pulse k c) F

theorem exact_half (i : D) (c : ix) (F : Test) :
    bias k i c F = 2 * FirstPair.gap k c (average i F) :=
  twice i χ Z (pulse k c) F

theorem fit (P : Polynomial ℕ) (i : D) (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    Mixture (signals k) (reader k i F) ((FirstMask.budget P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hg,he⟩ := view_cost i
    (Classical.choose (FirstMask.translation (k := J) i b)) hf
  exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hg t).budget (FirstMask.bound k P),he⟩

theorem avg_fit (P : Polynomial ℕ) (i : D) (F : Test) (hf : Mixture (signals k) F (P.eval k)) :
    Mixture (signals k) (average i F) ((FirstMask.budget P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hg,he⟩ := average_cost i hf
  exact ⟨I,hI,p,f,hp,ht,fun t ↦ (hg t).budget (FirstMask.bound k P),he⟩

def Only (F : offer) (δ : ℝ) := ∀ (e : E₀) (i : D) (c : ix), i.val = 0 → c.val = 0 →
  bias k i c (reader k i (FirstPair.compiled k e F)) ≤ δ

theorem exists_row (c : ix) : ∃ i : D, i.val = 0 := by
  obtain ⟨x,_,_,_⟩ := Triangle.covers c
  exact ⟨⟨0,lt_of_le_of_lt (Nat.zero_le _) x.isLt⟩,rfl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstSample
