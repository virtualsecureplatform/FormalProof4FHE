import FormalProof4FHE.LWE.GSWOneCircularWordPackingTranscript

/-! # Decoding all pair equations from distinct slots in wide ciphertexts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedTriangle
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open GSWQuadraticPreimageGSW
open NativeTriangle (test)
open NativeBias (uniform_average iid_average)
open RoundTriangle (maskWidth tail)
open WordPacking (slice select masks)

/-! ## Decoding a packed batch at each fixed key, mask and supported error tape -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "G" => Restriction.internal e g pub
local notation "loss" => Reduction.loss (errorCount g n pub)
local notation "mag" => LatticeCrypto.centeredRepr
variable {w R L h' E b : ℕ} [NeZero w] [NeZero h']
local notation "Wide" => ZMod w
local notation "WideMask" => Recycle.Table (Recycle.Vec w d) R
local notation "WideBody" => Fin R → ZMod w
local notation "Tag" => Bits d → Fin R → ZMod w
local notation "WideTable" => BatchTranscript (ZMod w) d R
local notation "Layout" => Fin (d.choose 2) ↪ Fin R × Fin L
local notation "wide" s:arg => binaryEmbed (R := ZMod w) s
local notation "read" i:arg j:arg => test u v (UniformInterval.sample q i j)
  (NativeTriangle.correction e g pub a l)
local notation "fee" i:arg j:arg B:arg X:arg => (Reduction.loss (errorCount g n pub) i j
    (NativeResize.movement d (d.choose 2) u B) +
    TableSeed.realCost v (errorCount g n pub) X) + Reduction.loss (errorCount g n pub) i j (2^a)
local notation "target" i:arg j:arg => NativeTriangle.realCost v u d (errorCount g n pub) i j

def source (χ : ProbComp Wide) (Z : Tag) : ProbComp WideTable := do
  let s ← $ᵗ Bits d
  let f ← ProbComp.sampleIID R χ
  let X ← $ᵗ WideMask
  pure (encode (wide s) X (f + Z s))

def Matches (p b : ℕ) (ι : Layout) (Z : Tag) :=
  ∀ s, select p ι (Z s) = Triangle.signal b s

omit [NeZero h'] [NeZero h] in
theorem point (hp : p = v*h) (hq : q = u*v) (hl : q = l*p)
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (r t B : ℕ) (hs : ∀ j : Fin g.levels, 2^(j.val-a)*(l*B) ≤ 2^a)
    (hw : w = p^L*h') (ι : Layout) (Z : Tag) (hz : Matches p b ι Z)
    (hB : d + E + 2 ≤ B) (F : Funs) (X : WideMask) (s : Bits d) (f : WideBody)
    (hf : ∀ i, (mag (f i)).natAbs ≤ E) :
    |Pr[= true | (read r t) F (slice p ι (encode (wide s) X (f + Z s)))].toReal -
      score (BareTriangle.output e g pub r t s true) F| ≤ fee r t B (masks p ι X) := by
  obtain ⟨f',hf',he⟩ := WordPacking.encoded (p := p) ⟨h',hw⟩ ι s X f (Z s) hf
  rw [he,hz]
  exact TableSeed.point e g pub a hp hq hl ha hb hg r t B hs F _ s f'
    (fun j ↦ (hf' j).trans hB) true

theorem fixed (hp : p = v*h) (hq : q = u*v) (hl : q = l*p)
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (r t B : ℕ) (hs : ∀ j : Fin g.levels, 2^(j.val-a)*(l*B) ≤ 2^a)
    (hw : w = p^L*h') (ι : Layout) (Z : Tag) (hz : Matches p b ι Z)
    (hB : d + E + 2 ≤ B) (F : Funs) (s : Bits d) (f : WideBody)
    (hf : ∀ i, (mag (f i)).natAbs ≤ E) :
    |(𝔼 X : WideMask, Pr[= true | (read r t) F (slice p ι (encode (wide s) X (f + Z s)))].toReal) -
      score (BareTriangle.output e g pub r t s true) F| ≤ (target r t) B a := by
  rw [← Finset.expect_const (ι := WideMask) Finset.univ_nonempty
      (score (BareTriangle.output e g pub r t s true) F),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun X _ ↦
    point e g pub a hp hq hl ha hb hg r t B hs hw ι Z hz hB F X s f hf).trans ?_)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [WordPacking.masks_uniform hw ι (TableSeed.realCost v M)]
  exact add_le_add (add_le_add le_rfl (TableSeed.mask_mean hp)) le_rfl

theorem real (hp : p = v*h) (hq : q = u*v) (hl : q = l*p)
    (ha : 2^a = l*2^b) (hb : v ∣ 2^b) (hg : g.base = 2)
    (r t B : ℕ) (hs : ∀ j : Fin g.levels, 2^(j.val-a)*(l*B) ≤ 2^a)
    (hw : w = p^L*h') (ι : Layout) (Z : Tag) (hz : Matches p b ι Z)
    (hB : d + E + 2 ≤ B) (χ : ProbComp Wide)
    (hf : ∀ x ∈ support χ, (mag x).natAbs ≤ E) (F : Funs) :
    |score (source χ Z) ((read r t) F ∘ slice p ι) -
      score (Core.block e g pub r t) F| ≤ (target r t) B a := by
  simp only [score,source,Core.block,bind_assoc,LawfulMonad.pure_bind,Function.comp_apply,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← expectation_const (ProbComp.sampleIID R χ)
    (expectation (Reduction.draw G r t s 0) fun x ↦ Pr[= true | F x].toReal)]
  refine iid_average _ _ _ fun f h ↦ ?_
  have hy := fixed e g pub a hp hq hl ha hb hg r t B hs hw ι Z hz hB F s f
    (fun i ↦ hf _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f h i))
  simpa only [score,PartialSearch.event,BareTriangle.output,ite_true] using hy

end

/-! ## Projection of the uniform branch with the same choice of slots -/

section

variable {q p u v h l n d o : ℕ} [NeZero q] [NeZero p] [NeZero u] [NeZero v] [NeZero h] [NeZero l]
variable (e : Fin d ⊕ Fin o ≃ Fin n) (g : GSWGadget.Parameters q) (pub a : ℕ)
local notation "M" => errorCount g n pub
local notation "N" => d.choose 2
local notation "Tri" => BatchTranscript (ZMod p) d (d.choose 2)
local notation "Batch" => BatchTranscript (ZMod q) d (errorCount g n pub)
local notation "Funs" => BatchTranscript (ZMod q) d (errorCount g n pub) → ProbComp Bool
local notation "W" => UniformInterval.sample q
variable {w R L h' E b : ℕ} [NeZero w] [NeZero h']
local notation "WideTable" => BatchTranscript (ZMod w) d R
local notation "Layout" => Fin (d.choose 2) ↪ Fin R × Fin L

theorem uniform (hw : w = p^L*h') (ι : Layout) (F : Tri → ProbComp Bool) :
    score ($ᵗ WideTable) (F ∘ slice p ι) = score ($ᵗ Tri) F := by
  simp only [score,Function.comp_apply,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact WordPacking.slice_uniform hw ι (fun Y ↦ Pr[= true | F Y].toReal)

theorem fair (hp : p = v*h) (hq : q = u*v) (hw : w = p^L*h') (ι : Layout)
    (r t : ℕ) (Z : Tri → Batch) (F : Funs) :
    |score ($ᵗ WideTable) (test u v (W r t) Z F ∘ slice p ι) - score ($ᵗ Batch) F| ≤
      Recycle.cost N M (Fintype.card (Recycle.Col v d)) := by
  rw [uniform hw]
  exact NativeTriangle.uniform hp hq _ Z F

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedTriangle
