import FormalProof4FHE.LWE.GSWOneCircularNativeOffsetTransfer

/-! # Changing one low bit of a compressed label in the stored experiment -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "D" => dimension (atRoot k)

local notation "im" => HelperEntropy.Image k
local notation "budget" => NativeHints.budget k
local notation "M₀" => count (atRoot k)+count (atRoot k)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Store" => StoredParity.Circuit.View k
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
open NativeOrbit (actual contrast key reference responseDiff Secure Views Near)
open HelperEntropy (modulus_split)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "rootIndex" => atRoot k
local notation "RingAt" => ZMod (modulus (atRoot k))
local notation "Short" => Fin (M₀) → ZMod (modulus (atRoot k))
local notation "Middle" => Matrix (Fin N) (Fin (M₀)) (ZMod (modulus (atRoot k)))
local notation "MaskLow" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "LabelMap" => Bits (dimension k) → (Middle) → im → im
local notation "Mix" => Recycle.Coins (M₀) (count k)
local notation "Errors" => matrixErrorSampler N (M₀) (narrow (atRoot k))
local notation "Noise" => ProbComp.sampleIID M (fresh k)
local notation "Prj" => HelperEntropy.Projection k
local notation "Hub" => HelperEntropy.Base k

open HelperEntropy (cell imageLoss)
open NativeHints (read_gates read_uniform)
open NativeOrbit (as_expectation)
open Mini.Remix.Roll.Wet.Public (uniformRate)

/-- All remaining randomness after fixing the compressed masks X
and the projected linear responses y. -/
def finish (hk : rootIndex ≤ k) (X : Middle) (y : Short) : ProbComp (Obs) := do
  let c ← $ᵗ MaskLow
  let h ← $ᵗ Mix
  let E ← Errors
  let e ← Noise
  return (HelperEntropy.expand (modulus k) c h (X + E),
    (HelperEntropy.high (modulus_split k hk) ∘ Recycle.mix y h) + e)

def sample (hk : rootIndex ≤ k) (L : LabelMap) : Seen := fun s ↦ do
  let C ← $ᵗ Prj
  let Y ← $ᵗ Hub
  let z := binaryEmbed s ᵥ* C
  let X ← finish k hk (C*Y) ((z + L s (C*Y) z) ᵥ* Y)
  return save (X + mark s)

def loose (hk : rootIndex ≤ k) : Seen := fun s ↦ do
  let C ← $ᵗ Prj
  let Y ← $ᵗ Hub
  let v ← $ᵗ (im)
  let X ← finish k hk (C*Y) (v ᵥ* Y)
  return save (X + mark s)

noncomputable def weightAt (hk : rootIndex ≤ k) (d : offer) (s : Ks) (X : Middle) (y : Short) :=
  expectation (finish k hk X y) fun Y ↦ (responseDiff k d s (save (Y + mark s)))^2

theorem weight_nonneg (hk : rootIndex ≤ k) (d : offer) (s : Ks) (X : Middle) (y : Short) :
    0 ≤ weightAt k hk d s X y :=
  (expectation_const _ 0).symm.le.trans (Span.mono_E _ fun _ ↦ sq_nonneg _)

theorem sample_contrast (hk : rootIndex ≤ k) (d : offer) (L : LabelMap) :
    contrast k (sample k hk L) d =
      𝔼 s, perturbed (binaryEmbed s) (weightAt k hk d s) (L s) := by
  simp only [contrast,sample,SquaredBias.expectation_bind_nested,expectation_pure,perturbed,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,weightAt]

theorem loose_contrast (hk : rootIndex ≤ k) (d : offer) :
    contrast k (loose k hk) d =
      𝔼 s, independent (d := D) (weightAt k hk d s) := by
  simp only [contrast,loose,SquaredBias.expectation_bind_nested,expectation_pure,independent,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,weightAt]

theorem genuine_eq (hk : rootIndex ≤ k) (d : offer) :
    contrast k (genuine k) d = contrast k (sample k hk 0) d := by
  simp only [contrast,genuine,dite_eq_left hk,NativeAux.compressedView,expectation_map,
    NativeAux.draw,sample,finish,SquaredBias.expectation_bind_nested,expectation_pure,Pi.zero_apply,
    add_zero,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.compressed,NativeMeasure.self]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_congr rfl fun C _ ↦ ?_
  conv_rhs =>
    rw [Finset.expect_comm]
    arg 2
    ext
    rw [Finset.expect_comm]

theorem loose_score (hk : rootIndex ≤ k) (s : Ks) (f : Store → Bool) :
    score (loose k hk s) (fun Y ↦ pure (f Y)) =
      𝔼 C : Prj, 𝔼 z, cell k hk (NativeHints.read k f (mark s)) C z := by
  simp only [score,loose,finish,PartialSearch.event,Amplify.pure_flag,
    SquaredBias.expectation_bind_nested,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,cell,NativeHints.read,HelperEntropy.compressed]
  apply Finset.expect_congr rfl
  intro C _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro c _
  rw [Finset.expect_comm]

/-! ## The independent image -/

open HelperEntropy (cell imageLoss signals)
open Mini.Remix.Roll.Wet.Public (uniformRate)
open NativeHints (read_gates read_uniform)
open SquaredBias (expectation_sub)
open NativeOrbit (Close)

noncomputable def blankMean (hk : rootIndex ≤ k) (f : Obs → Bool) :=
  𝔼 C : Prj, 𝔼 z, cell k hk f C z

theorem complement (hk : rootIndex ≤ k) (f : Obs → Bool) :
    blankMean k hk (NativeHints.choose k false f) = 1 - blankMean k hk f := by
  have hh (X : Obs) :
      flag (NativeHints.choose k false f X = true) = 1 - flag (f X = true) := by
    cases h : f X <;> simp [flag,NativeHints.choose,h]
  simp only [blankMean,cell,hh,expectation_sub,expectation_const,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

theorem blank_bound (hk : rootIndex ≤ k) {r : ℕ} {ε : ℝ}
    (h : ∀ f : Obs → Bool, Builds (signals k) {f} (r+1) →
      HelperEntropy.model k hk (fun _ ↦ f) ≤ uniformRate f + ε)
    (f : Obs → Bool) (hf : Builds (signals k) {f} r) :
    |blankMean k hk f - uniformRate f| ≤ ε + imageLoss k := by
  have hh (G : Obs → Bool) (hg : Builds (signals k) {G} (r+1)) :
      blankMean k hk G ≤ uniformRate G + ε + imageLoss k :=
    (HelperEntropy.independent_le k hk G).trans (add_le_add (h G hg) le_rfl)
  have hm := hh (NativeHints.choose k false f) (combine hf (.constant _ false) fun x _ ↦ !x)
  rw [complement,NativeHints.choose_uniform] at hm
  exact abs_le.mpr ⟨by linarith only [hm],by linarith only [hh f (hf.budget (Nat.le_succ _))]⟩

def independentKey : Views := fun i ↦ if hk : atRoot i ≤ i then loose i hk else reference i

theorem independent_close (hl : Hard dimension) : Close independentKey reference := by
  intro P
  obtain ⟨ε,he,h⟩ := HelperEntropy.public_model hl (queryPoly P+1)
  refine ⟨_,negligible_ofReal_add he HelperEntropy.image_small,?_⟩
  filter_upwards [smaller,h] with i hk hi
  intro s d hd
  obtain ⟨f,hf,hm⟩ := fix d hd (independentKey i s) (reference i s)
  refine hm.trans ?_
  unfold Extrapolate.delta
  rw [independentKey,dite_eq_left hk,loose_score]
  unfold reference
  rw [read_uniform i _ (NativeMeasure.self i s)]
  simp only [Polynomial.eval_add,Polynomial.eval_one] at hi
  exact blank_bound i hk (hi hk) _ (read_gates i P f hf _)

theorem independent_secure (hl : Hard dimension) : Secure independentKey :=
  (independent_close hl).secure NativeOrbit.reference_secure

/-! ## A uniform bound for admissible offsets -/

theorem finite (hk : rootIndex ≤ k) (L : LabelMap) (l : ℕ)
    (h : ∀ s, Admissible (L s) l) (d : offer) :
    contrast k (sample k hk L) d ≤
      (2 + 2*(l:ℝ)) * contrast k (independentKey k) d := by
  rw [sample_contrast,independentKey,dite_eq_left hk,loose_contrast,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  have hq : ∃ l, modulus rootIndex = 2^l := ⟨width rootIndex,by unfold modulus; rfl⟩
  exact bounded (n := N) (d := D) (r := M₀) hq (binaryEmbed s)
    (weightAt k hk d s) (weight_nonneg k hk d s) (L s) (h s)

abbrev Offsets := ∀ i, Bits (dimension i) →
  Matrix (Fin (dimension i)) (Fin (count (atRoot i)+count (atRoot i))) (ZMod (modulus (atRoot i))) →
    HelperEntropy.Image i → HelperEntropy.Image i

def altered (L : Offsets) : Views := fun i ↦
  if hk : atRoot i ≤ i then sample i hk (L i) else reference i

theorem secure (hl : Hard dimension) (L : Offsets) (P : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∀ s, Admissible (L i s) (P.eval i)) :
    Secure (altered L) := by
  intro B d hd
  refine negligible_of_eventuallyLE ?_ (scaled (2 + 2*P) (independent_secure hl B d hd))
  filter_upwards [h,smaller] with i hi hk
  apply ENNReal.ofReal_le_ofReal
  rw [altered,dite_eq_left hk,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact finite i hk _ _ hi _

/-! ## Toggling a single low bit -/

open NativePivot (swap low low_swap val_write)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "slot" => Fin (dimension (atRoot k))
local notation "Choice" => Bits (dimension k) → (Middle) → im → Fin (dimension (atRoot k))

def move (i : slot) (z : im) : im :=
  Pi.single i (NativePivot.swap rootIndex (z i) - z i)

theorem move_eq (i : slot) (z : im) :
    z + move k i z = Function.update z i (NativePivot.swap rootIndex (z i)) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [move]
  simp [move,hj]

theorem bit_changed (i : slot) (z : im) :
    NativePivot.low rootIndex ((z + move k i z) i) = !(NativePivot.low rootIndex (z i)) := by
  rw [move_eq,Function.update_self,low_swap]

theorem upper_same (i : slot) (z : im) :
    ((z + move k i z) i).val / 2 = (z i).val / 2 := by
  rw [move_eq,Function.update_self,NativePivot.swap,val_write]
  cases NativePivot.low rootIndex (z i) <;> simp only [Bool.not_false,Bool.not_true,
    Bool.toNat_false,Bool.toNat_true] <;> omega

def unitAt (i : slot) (b : Bool) : im := Pi.single i (if b then -1 else 1)

theorem unitAt_self (i : slot) (b : Bool) : unitAt k i b ⬝ᵥ unitAt k i b = 1 := by
  cases b <;> simp [unitAt,dotProduct_single]

theorem move_unit (i : slot) (z : im) :
    move k i z = unitAt k i (NativePivot.low rootIndex (z i)) := by
  have hh (x : RingAt) : NativePivot.swap rootIndex x - x =
      if NativePivot.low rootIndex x then -1 else 1 := by
    have he := NativePivot.write_low rootIndex x
    conv_lhs => rhs; rw [← he]
    rw [NativePivot.swap]
    cases NativePivot.low rootIndex x <;> simp [NativePivot.write]
  simp only [move,hh,unitAt]

def change (a : Choice) : LabelMap := fun s X z ↦ move k (a s X z) z

theorem change_ok (a : Choice) (s : Ks) :
    Admissible (change k a s) (D*2) := by
  let U := Finset.univ.image (fun p : (slot) × Bool ↦ unitAt k p.1 p.2)
  refine ⟨U,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨_,unitAt_self _ _ _⟩
  intro X z
  right
  exact Finset.mem_image.mpr ⟨(a s X z,NativePivot.low rootIndex (z (a s X z))),
    Finset.mem_univ _,(move_unit k _ _).symm⟩

abbrev Positions := ∀ i, Bits (dimension i) →
  Matrix (Fin (dimension i)) (Fin (count (atRoot i)+count (atRoot i))) (ZMod (modulus (atRoot i))) →
    HelperEntropy.Image i → Fin (dimension (atRoot i))

def flipped (a : Positions) : Views := altered (fun i ↦ change i (a i))

theorem flipped_secure (hl : Hard dimension) (a : Positions) : Secure (flipped a) := by
  apply secure hl _ (size * 2)
  filter_upwards [smaller] with i hi
  intro s
  obtain ⟨U,hu,h⟩ := change_ok i (a i) s
  refine ⟨U,hu.trans ?_,h⟩
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq,dim_formula,dim_formula]
  gcongr

noncomputable def bitGap (a : Positions) (d : offer) :=
  |contrast k (genuine k) d - contrast k (flipped a k) d|

theorem circular_iff_bit (hl : Hard dimension) (a : Positions) :
    Circular ↔ ∀ (B : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d B →
      negligible (fun i ↦ ENNReal.ofReal (bitGap i a (d i))) := by
  rw [circular_iff hl]
  constructor
  · intro h B d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (h B d hd) (flipped_secure hl a B d hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    simpa only [bitGap,abs_of_nonneg (NativeOrbit.nonnegative i _ _)] using
      abs_sub (contrast i (genuine i) (d i)) (contrast i (flipped a i) (d i))
  intro h B d hd
  refine negligible_of_le ?_ (negligible_ofReal_add (h B d hd) (flipped_secure hl a B d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.NativeOffset
