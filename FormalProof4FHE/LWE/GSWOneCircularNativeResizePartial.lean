import FormalProof4FHE.LWE.GSWOneCircularNativeResizeBound

/-! # Security with a smaller block of omitted controls -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeResize
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

/-! ## A free block at the native assumption with wide errors -/

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "trial" => Tangent.Twin.fixed (fresh k) (count k)
local notation "unif" => ($ᵗ (HelperEntropy.Observation k))
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wires" => HelperEntropy.signals k
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

theorem pricing (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, 0 ≤ ε i ∧
        Price i (fresh i) (dimension (atRoot i)) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := labeled hl (queryPoly P) J
  refine ⟨fun i ↦ max (ε i) 0,?_,?_⟩
  · simpa using he
  filter_upwards [h] with i hi
  refine ⟨le_max_right _ _,?_⟩
  intro e b L hL hj z F hf
  have hu := hi L hj z (fun l ↦ pad i e b (F l)) (fun l ↦ pad_gate i e b _ P (hf l))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) (hu.trans (le_max_left _ _))
  intro a _
  exact congrArg abs (congrArg₂ (· - ·) (pad_real i (fresh i) e b a (F (z a)))
    (pad_fair i e b (F (z a))))

def query (d : offer) (z : Obs) : Check :=
  fun X ↦ d (save (X + z))

theorem query_gate (d : offer) (P : Polynomial ℕ) (hd : Mixture S d (P.eval k)) (z : Obs) :
    Mixture Wires (query k d z) ((queryPoly P).eval k) := by
  obtain ⟨I,hI,p,f,hp,ht,hf,he⟩ := hd
  exact ⟨I,hI,p,fun i ↦ NativeHints.read k (f i) z,hp,ht,
    fun i ↦ NativeHints.read_gates k P _ (hf i) z,fun _ ↦ he _⟩

theorem query_fresh (d : offer) (z : Obs) (s : Ks) :
    score (trial s) (query k d z) = score (translated k s z) d := by
  unfold query
  simp only [score,NativeHints.translated,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind]

theorem query_fair (d : offer) (z : Obs) :
    score unif (query k d z) = score uniformView d := by
  simp only [score,query,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight z) _ _ (fun _ ↦ rfl)

theorem priced (P : Polynomial ℕ) {m : ℕ} {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) m δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) (Z : Move) (T : Ks → Cells)
    (hT : Consistent T) (hm : ∀ s, Few k (query k d ∘ Z) (T s) s m) :
    (𝔼 s, |score (translated k s (Z s)) d - score uniformView d|) ≤
      δ + 𝔼 s, NativeBlock.shortfall k D (T s) := by
  have hx := NativeBlock.priced k (fresh k) hp hδ (query k d ∘ Z)
    (fun _ ↦ query_gate k d P hd _) T hT hm
  simpa only [NativeBlock.loss,Function.comp_apply,query_fresh,query_fair] using hx

end

/-! ## Fresh GSW with an adaptive set of omitted secret bits -/

section

open NativeBlock (Price Few pad pad_gate pad_real pad_fair Apart Consistent)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeNoisy (length base hint test rate)
open NativeHints (translated)
open NativeShift (shifted shift_blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => dimension (atRoot k)
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Cells" => Finset (Fin (dimension k))
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (toZero zero_bound
  difference discrepancy)

def ConstantOn (T : Ks → Cells) (X : Move) :=
  ∀ s v, Apart (T s) s v → X v = X s

theorem comparison (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) (Z : Move) (T : Ks → Cells)
    (hT : Consistent T) (ht : ∀ s, D ≤ (T s).card) (hZ : ConstantOn k T Z) :
    (𝔼 s, |score (translated k s (Z s)) d - score uniformView d|) ≤ δ := by
  have hm : ∀ s, Few k (query k d ∘ Z) (T s) s 1 := by
    intro s
    refine ⟨{NativeBlock.row k (query k d (Z s))},by simp,fun v hv ↦ ?_⟩
    simp only [Finset.mem_singleton,Function.comp_apply,hZ s v hv]
  have hu (s : Ks) : NativeBlock.shortfall k D (T s) = 0 :=
    ite_eq_right (not_lt.mpr (ht s))
  simpa only [hu,Finset.expect_const Finset.univ_nonempty,add_zero] using
    priced k P hp hδ d hd Z T hT hm

theorem controls (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) (x : Ks → Ks) (T : Ks → Cells)
    (hT : Consistent T) (ht : ∀ s, D ≤ (T s).card)
    (hx : ∀ s v, Apart (T s) s v → x v = x s) :
    toZero k d x ≤ δ + δ := by
  have a := comparison k P hp hδ d hd (stamp g pub ∘ x) T hT ht
    (fun s v hv ↦ congrArg (stamp g pub) (hx s v hv))
  have b := comparison k P hp hδ d hd (fun _ ↦ stamp g pub (blank k)) T hT ht
    (fun _ _ _ ↦ rfl)
  refine (zero_bound k d x).trans (le_trans ?_ (add_le_add a b))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simp only [difference,NativeHints.as_message,Function.comp_apply]
  exact (abs_sub_le _ (score uniformView d) _).trans
    (add_le_add le_rfl (le_of_eq (abs_sub_comm _ _)))

theorem adaptive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (x : ∀ i, Bits (dimension i) → Bits (dimension i))
    (T : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)))
    (h : ∀ᶠ i in atTop, Consistent (T i) ∧
      (∀ s, dimension (atRoot i) ≤ (T i s).card) ∧
      ∀ s v, Apart (T i s) s v → x i v = x i s) :
    negligible (fun i ↦ ENNReal.ofReal (toZero i (d i) (x i))) := by
  obtain ⟨δ,he,hp⟩ := pricing hl (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hp,h] with i hi hi'
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal
    (controls i P hi.2 hi.1 _ (hd i) _ _ hi'.1 hi'.2.1 hi'.2.2)

theorem partial_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (T : ∀ i, Finset (Fin (dimension i)))
    (hT : ∀ᶠ i in atTop, dimension (atRoot i) ≤ (T i).card) :
    negligible (fun i ↦ ENNReal.ofReal
      (toZero i (d i) (NativeHints.restore i (T i) ∘ NativeHints.record i (T i)))) := by
  apply adaptive_secure hl P d hd _ (fun i _ ↦ T i)
  filter_upwards [hT] with i hi
  refine ⟨fun _ _ _ ↦ rfl,fun _ ↦ hi,fun s v hv ↦ congrArg (NativeHints.restore i (T i)) ?_⟩
  exact funext fun j ↦ hv j.val (Finset.mem_compl.mp j.property)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeResize
