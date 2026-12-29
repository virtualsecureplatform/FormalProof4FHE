import FormalProof4FHE.LWE.GSWOneCircularOmitChallengeWires

/-! # Full security via one uniform short-table response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open TFHE.NoiseBounds

/-! ## Moving an arbitrary response change through the conversion -/

section

open IntervalCover (radiusAt noise)
open FreeSet (aux index)
open IntervalTriangle (Table signals)
open NativeShift (shifted shifted_gates)
open SecretFilter (translated)
open NativePublic (bump)

section
variable (k : ℕ)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "a" => width k - width (FreeSet.index k) / 3
local notation "part" => BatchTranscript (ZMod (modulus k)) (aux k) (count k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "outer" => Bits (dimension k - aux k)
local notation "ext" => Restriction.Masks (modulus k) (dimension k-aux k) (count k)
local notation "Obs" => HelperEntropy.Observation k
local notation "shift" z:arg => NativeTriangle.correction e (native k) (publicSamples k)
  (width k-width (FreeSet.index k)/3) (2^(width k-width (FreeSet.index k))) z

def place (Y₀ : part) : Obs := (Restriction.masks e (Y₀.1,0),Y₀.2)

theorem affine (X Y₀ : part) (b₀ : outer) (A : ext) :
    Restriction.extend e g pub b₀ A (X+Y₀) =
      Restriction.extend e g pub b₀ A X + place k e Y₀ := by
  refine Prod.ext ?_ ?_
  · ext i j
    change Sum.elim (X.1 + Y₀.1) A (e.symm i) j - Restriction.shift e g pub b₀ i j =
      Sum.elim X.1 A (e.symm i) j - Restriction.shift e g pub b₀ i j +
        Sum.elim Y₀.1 (0 : ext) (e.symm i) j
    cases e.symm i with
    | inl x =>
      change X.1 x j + Y₀.1 x j - _ = X.1 x j - _ + Y₀.1 x j
      abel
    | inr x =>
      change A x j - _ = A x j - _ + 0
      rw [add_zero]
  simp only [Restriction.extend,place,Prod.snd_add]
  abel

theorem move_batch (F : offer) (Y₀ : part) :
    NativeTriangle.move (Restriction.reduce e g pub F) Y₀ =
      Restriction.reduce e g pub (shifted k F (place k e Y₀)) := by
  funext X
  simp only [NativeTriangle.move,Restriction.reduce,affine,liftObserver,NativeShift.shifted,
    IntervalCover.Circuit.Gates.Decode.unpack,readView_storeTranscript]

def offset (c : ix) (z : R) : Obs := place k e (shift (bump c z))

theorem transport (F : offer) {c : ix} (hc : c.val = 0) (z : R) (X : Table k) :
    compiled k e F (X + bump c z) = compiled k e (shifted k F (offset k e c z)) X := by
  unfold compiled compile NativeTriangle.test
  rw [unchanged c hc,TableShift.correction_add e g pub a (IntervalTriangle.lift k)]
  have he : NativeTriangle.move (Restriction.reduce e g pub F) (shift X + shift (bump c z)) =
      NativeTriangle.move
        (NativeTriangle.move (Restriction.reduce e g pub F) (shift (bump c z))) (shift X) :=
    funext fun t ↦ congrArg (Restriction.reduce e g pub F)
      (add_assoc t (shift X) (shift (bump c z))).symm
  rw [he,move_batch]
  rfl

end

end

/-! ## Comparing a uniform first response with the public gadget shift -/

section

open IntervalCover (radiusAt noise)
open FreeSet (aux index)
open IntervalTriangle (Table signals)
open NativeShift (shifted shifted_gates)
open SecretFilter (translated)
open NativePublic (bump)

section
variable (k : ℕ)
local notation "M" => count k
local notation "q" => modulus k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "D" => Fin (aux k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)

variable (e : Fin (aux k) ⊕ Fin (dimension k-aux k) ≃ Fin (dimension k))
local notation "inc" i:arg => e (Sum.inl i)
local notation "ix" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "src" => IntervalTriangle.source k
local notation "ε" => IntervalTriangle.cost k
local notation "ext" => Restriction.Masks (modulus k) (dimension k-aux k) (count k)
local notation "shift" z:arg => NativeTriangle.correction e (native k) (publicSamples k)
  (width k-width (FreeSet.index k)/3) (2^(width k-width (FreeSet.index k))) z

theorem clipped {i j : D} (hij : i < j) :
    offset k e (Triangle.rank i j hij) ((2:R)^b) =
      (0, FirstPair.clip k (inc i) (inc j)) := by
  change place k e (shift (FirstPair.spike k (Triangle.rank i j hij))) = _
  rw [FirstPair.correction_eq]
  refine Prod.ext ?_ rfl
  ext x y
  change Sum.elim (0 : Restriction.Masks q d M) (0 : ext) (e.symm x) y = 0
  cases e.symm x <;> rfl

theorem comparison (he : B ≤ v) (F : offer) {c : ix} (hc : c.val = 0) (z : R) :
    |FirstSample.gap src (Pi.single c z) (compiled k e F) -
      (|score realView F - translated k F (offset k e c z)|)| ≤ (ε+ε)+(ε+ε) := by
  change |(|score src (compiled k e F) -
    score src (fun X ↦ compiled k e F (X+bump c z))|) - _| ≤ _
  simp only [transport k e F hc,translated]
  exact FirstPair.estimate (close k e he F) (close k e he _)

theorem move_reader (F : offer) {c : ix} (hc : c.val = 0) (z : R) :
    ResponsePad.translated c z (compiled k e F) = compiled k e (shifted k F (offset k e c z)) :=
  funext (transport k e F hc z)

theorem bridge (he : B ≤ v) (F : offer) {c : ix} (hc : c.val = 0) :
    FirstPair.gap k c (FirstPair.compiled k e F) ≤
      ResponsePad.distance src 1 c (compiled k e F) +
        ResponsePad.distance src 1 c (compiled k e (shifted k F (offset k e c ((2:R)^b)))) +
          ((ε+ε)+((ε+ε)+(ε+ε))) := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  have ho := (abs_le.mp (FirstPair.compare k e he F hij)).2
  have hn := comparison k e he F hc ((2:R)^b)
  rw [clipped] at hn
  have hp := ResponsePad.pulse src 1 (Triangle.rank i j hij) (compiled k e F) ((2:R)^b)
  rw [one_mul,move_reader k e F hc] at hp
  unfold FirstPair.storedGap at ho
  linarith only [ho,(abs_le.mp hn).1,hp]

end

end

/-! ## An equivalent uniform first-response game for the original observers -/

section

open ActiveSet (Full)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FirstPair (cost_nn)
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

def Only (k : ℕ) (F : ViewObserver k) (δ : ℝ) :=
  ∀ (e : Fin (FreeSet.aux k) ⊕ Fin (dimension k-FreeSet.aux k) ≃ Fin (dimension k))
    (c : Fin ((FreeSet.aux k).choose 2)), c.val = 0 →
    ResponsePad.distance (IntervalTriangle.source k) 1 c (compiled k e F) ≤ δ

def One := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) → Only i F (δ i)

theorem necessary (hl : regular) (hs : Full) : One := by
  have hu := SecretFilter.uniform_real hl hs
  intro P
  obtain ⟨ε,he,ht⟩ := hu P
  obtain ⟨γ,hg,hv⟩ := hu (queryPoly P)
  have hh := IntervalTriangle.small_cost
  have h₂ := negligible_ofReal_add hh hh
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add h₂ h₂)
    (negligible_ofReal_add he hg),?_⟩
  filter_upwards [IntervalTriangle.enough] with k hk
  have hn := add_nonneg (cost_nn k) (cost_nn k)
  refine ⟨add_nonneg (add_nonneg hn hn) (add_nonneg (ht k).1 (hv k).1),?_⟩
  intro F hf e c hc
  apply ResponsePad.to_average
  intro z
  rw [one_mul]
  exact (sub_le_iff_le_add.mp (abs_le.mp (comparison k e hk F hc z)).2).trans
    (add_le_add le_rfl ((SecretFilter.triangle k F _).trans
      (add_le_add ((ht k).2 F hf) ((hv k).2 _ (NativeShift.shifted_gates k P F hf _)))))

theorem sufficient (hl : regular) (hs : One) : Full := by
  apply FirstPair.sufficient hl
  intro P
  obtain ⟨δ,hd,ht⟩ := hs P
  obtain ⟨γ,hg,hv⟩ := hs (queryPoly P)
  have hh := IntervalTriangle.small_cost
  have h₂ := negligible_ofReal_add hh hh
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hd hg)
    (negligible_ofReal_add h₂ (negligible_ofReal_add h₂ h₂)),?_⟩
  filter_upwards [ht,hv,IntervalTriangle.enough] with k ht₀ hv₀ hk
  have hn := add_nonneg (cost_nn k) (cost_nn k)
  refine ⟨add_nonneg (add_nonneg ht₀.1 hv₀.1) (add_nonneg hn (add_nonneg hn hn)),?_⟩
  intro F hf e c hc
  exact (bridge k e hk F hc).trans
    (add_le_add (add_le_add (ht₀.2 F hf e c hc)
      (hv₀.2 _ (NativeShift.shifted_gates k P F hf _) e c hc)) le_rfl)

theorem full_iff (hl : regular) : Full ↔ One := ⟨necessary hl,sufficient hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.OmitChallenge
