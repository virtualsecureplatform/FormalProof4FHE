import FormalProof4FHE.LWE.GSWOneCircularRoundCarryRepresentation

/-! # A unit change in a carry with an ordinary rounded table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundCarry
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)




open RoundTriangle (Report truncate report)
open Sketch (accept)

open RoundTriangle (maskWidth tail)
open HelperEntropy (join high)
open VectorOnly (useRange)
open NativeTriangle (place)

/-! ## Exact score identities on the two consecutive tables -/

section

variable (f : DimFamily) (k : ℕ)
local notation "r" => scale k + atRoot k
local notation "e" => tail k
local notation "w" => tail k + (scale k + atRoot k)
local notation "p" => 2^(maskWidth k)
local notation "v" => 2^(scale k + atRoot k)
local notation "z" => 2^(tail k)
local notation "m" => 2^(tail k + (scale k + atRoot k))
local notation "y" => 2^(2*(scale k + atRoot k))
local notation "d" => f.len k
local notation "N" => Nat.choose (f.len k) 2
local notation "Tr" => RoundTriangle.Input f k
local notation "Keys" => Bits (f.len k)
local notation "L" => Recycle.Table (Recycle.Vec (2^(tail k + (scale k + atRoot k))) (f.len k))
  (Nat.choose (f.len k) 2)
local notation "H" => Recycle.Table (Recycle.Vec (2^(scale k + atRoot k)) (f.len k))
  (Nat.choose (f.len k) 2)
local notation "raw" => RoundTriangle.signals f k

abbrev Input := Report m v d × BatchTranscript (ZMod v) d N
def signals : Signals (Input f k) := wires m v d w r
def encodeView : Input f k → Tr := pack p y
def decodeView : Tr → Input f k := unpack m v

local notation "Test" => Input f k → ProbComp Bool
local notation "fair" F:arg => score ($ᵗ (Input f k)) F
local notation "Wire" => signals f k

theorem widths : maskWidth k = w+r ∧ 2*r = r+r := by
  unfold maskWidth
  omega

theorem mask_split : p = m*v := by rw [← pow_add,(widths k).1]
theorem body_split : y = v*v := by rw [← pow_add,(widths k).2]

theorem full {F : Tr → ProbComp Bool} {a : ℕ} (h : Mixture raw F a) :
    Mixture Wire (F ∘ encodeView f k) a := by
  have hb : Builds Wire (pull (encodeView f k) raw) 0 := by
    unfold RoundTriangle.signals
    rw [congrArg₂ (RoundTriangle.wires p y d) (widths k).1 (widths k).2]
    exact pack_size (mask_split k) (body_split k) rfl rfl
  simpa only [zero_add] using! NativeCoupled.compose _ hb h

theorem split {F : Test} {a : ℕ} (h : Mixture Wire F a) :
    Mixture raw (F ∘ decodeView f k) a := by
  have hb : Builds raw (pull (decodeView f k) Wire) 0 := by
    unfold RoundTriangle.signals
    rw [congrArg₂ (RoundTriangle.wires p y d) (widths k).1 (widths k).2]
    exact unpack_size («w» := w) («r» := r) («p» := p) («y» := y) rfl rfl
  simpa only [zero_add] using! NativeCoupled.compose _ hb h

noncomputable def at_key (s : Keys) (flag : Bool) (F : Test) :=
  𝔼 X : L, 𝔼 D : H, accept (F (view z s X D flag))

noncomputable def mean (flag : Bool) (F : Test) := 𝔼 s, at_key f k s flag F

noncomputable def gap (F : Test) := |mean f k true F - mean f k false F|

theorem joined (F : Tr → ProbComp Bool) (flag : Bool) :
    score (RoundTriangle.draw f k flag) F = mean f k flag (F ∘ encodeView f k) := by
  simp only [RoundTriangle.draw,RoundTriangle.source,score,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun s _ ↦
    real (mask_split k) (pow_add 2 e r) (body_split k) rfl s flag F

theorem plain (s : Keys) (F : Test) :
    RoundOrdinary.conditional f k s (F ∘ decodeView f k) =
      |at_key f k s false F - fair F| := by
  have hi : (F ∘ decodeView f k) ∘ pack p y = F := by
    funext X
    exact congrArg F (unpack_pack (mask_split k) (body_split k) X)
  rw [RoundOrdinary.conditional,real (mask_split k) (pow_add 2 e r) (body_split k) rfl,hi,
    ← uniform (mask_split k) (body_split k),hi]
  rfl

end

/-! ## A unit correction to the upper response in the full comparison -/

section

def observer (f : DimFamily) (k : ℕ) (D : ViewObserver k) :=
  RoundTriangle.observer f k D ∘ encodeView f k

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "test" i:arg => Input (useRange u) i → ProbComp Bool
local notation "wire" i:arg => RoundCarry.signals (useRange u) i
local notation "orig" i:arg D:arg => RoundTriangle.observer (useRange u) i D
local notation "judge" i:arg D:arg => observer (useRange u) i D
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "err" i:arg s:arg F:arg => |at_key (useRange u) i s false F -
  score ($ᵗ Input (useRange u) i) F|

theorem efficient (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    ∀ᶠ i in atTop, Mixture (wire i) (judge i (D i)) ((NativeTriangle.budget P).eval i) :=
  smaller.mono fun i hi ↦ full f i (RoundTriangle.efficient f i hi P _ (hd i))

theorem estimate (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ J.eval i →
        ∀ (z : (keys i) → L) (F : L → (test i)),
          (∀ l, Mixture (wire i) (F l) (P.eval i)) →
          (𝔼 s, err i s (F (z s))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := RoundOrdinary.estimate u hl P J
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L hL hj z F hf
  have ht := hi L hj z (fun l ↦ F l ∘ decodeView f i) (fun l ↦ split f i (hf l))
  simp only [plain] at ht
  exact ht

theorem equal (k : ℕ) (D : ViewObserver k) :
    RoundOrdinary.gap u k (orig k D) = gap f k (judge k D) := by
  rw [RoundOrdinary.gap,joined,joined]
  rfl

theorem close (hl : Hard u.dim) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - gap f i (judge i (D i))|) := by
  simpa only [equal] using RoundOrdinary.close u hl P D hd

theorem circular_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap f i (judge i (D i)))) := by
  simpa only [equal] using RoundOrdinary.circular_iff u hl

theorem sufficient (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap f i (F i)))) : Circular := by
  apply (circular_iff u hl).mpr
  intro P D hd
  exact hs (NativeTriangle.budget P) (fun i ↦ judge i (D i)) (efficient u P D hd)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundCarry
