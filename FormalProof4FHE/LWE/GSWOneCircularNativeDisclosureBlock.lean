import FormalProof4FHE.LWE.GSWOneCircularNativeDisclosureLabels

/-! # Leaving a smaller adaptive block of orientation bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (blank)
open Extrapolate (score)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot)
open NativeOrientation (pivot select act normal unpacked present unpacked_act charge prepend)
open NativePivot (low write swap place change turn revise)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open NativeHints (translated)

/-! ## Adaptive disclosure with a block retaining the smaller LWE dimension -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))

local notation "allBits" => (Finset.univ : Finset (Fin (dimension k)))
local notation "channel" => Bits (dimension k) → Bits (dimension k)

local notation "Family" => Bits (dimension k) → ViewObserver k
open Parity (combine)

open NativeBlock (Price Few Apart Consistent)
open NativeResize (query query_gate query_fresh query_fair)
local notation "costPoly" P:arg => queryPoly (NativeOrientation.charge + P)
local notation "Check" => HelperEntropy.Observation k → ProbComp Bool
local notation "LWE" => HelperEntropy.signals k

/-- The block can depend on bits read before receiving the normalized view.
Varying those in the block must preserve it. Each such variation selects
one of at most m acceptance functions on valid normalized views. -/
def Local (d : Family) (m : ℕ) :=
  ∃ A : Ks → Cells, Consistent A ∧ ∀ a, D ≤ (A a).card ∧
    ∃ B : Finset Ks, B.card ≤ m ∧ ∀ c, Apart (A a) a c → ∃ r ∈ B, ∀ X : Obs,
      Pr[= true | d c (save (normal k X))].toReal =
        Pr[= true | d r (save (normal k X))].toReal

def localMap (u : channel) := ∀ (T : Cells) s v, Apart T s v → Apart T (u s) (u v)

theorem false_local : localMap k (fun _ ↦ blank k) := fun _ _ _ _ _ _ ↦ rfl

theorem id_local : localMap k id := fun _ _ _ h ↦ h

theorem xor_local (u : channel) (hu : localMap k u) (b : Ks) :
    localMap k (fun s ↦ combine (u s) b) := by
  intro T s v hv i hi
  simp only [Parity.combine,hu T s v hv i hi]

def visit (b : Ks) (d : Family) (a : Ks) : Check :=
  query k (post k b (d a)) 0

theorem visit_eq (b : Ks) (d : Family) (a : Ks) (X : Obs) :
    visit k b d a X = d a (save (normal k (place k allBits b X))) := by
  simp only [visit,NativeResize.query,post,force,add_zero,unpacked,unpack,readView_storeTranscript]

theorem visit_size (P : Polynomial ℕ) (b : Ks) (d : Family)
    (hd : ∀ a, Mixture S (d a) (P.eval k)) (a : Ks) :
    Mixture LWE (visit k b d a) ((costPoly P).eval k) := by
  apply query_gate
  rw [Polynomial.eval_add]
  exact post_size k b _ (hd a)

theorem visit_error (b : Ks) (d : Family) (a s : Ks) :
    NativeBlock.loss k (fresh k) (visit k b d a) s = deviation k s (post k b (d a)) := by
  rw [NativeBlock.loss,visit,query_fresh,query_fair]
  rfl

theorem visit_few (b : Ks) (d : Family) {m : ℕ} (h : Local k d m)
    (z : channel) (hz : localMap k z) :
    ∃ T : Ks → Cells, Consistent T ∧ ∀ s, D ≤ (T s).card ∧
      Few k (visit k b d ∘ z) (T s) s m := by
  obtain ⟨A,hV,hr⟩ := h
  refine ⟨A ∘ z,fun s v hv ↦ hV _ _ (hz _ _ _ hv),fun s ↦ ⟨(hr _).1,?_⟩⟩
  obtain ⟨B,hB,hc⟩ := (hr (z s)).2
  refine ⟨B.image (NativeBlock.row k ∘ visit k b d),Finset.card_image_le.trans hB,?_⟩
  intro v hv
  obtain ⟨r,hr',he⟩ := hc (z v) (hz _ _ _ hv)
  refine Finset.mem_image.mpr ⟨r,hr',?_⟩
  funext X
  simp only [Function.comp_apply,NativeBlock.row,visit_eq]
  exact (he _).symm

theorem paid_of_local (P : Polynomial ℕ) (d : Family) (hd : ∀ a, Mixture S (d a) (P.eval k))
    {m : ℕ} (h : Local k d m) {ε : ℝ} (he : 0 ≤ ε)
    (hp : Price k (fresh k) D ((costPoly P).eval k) m ε)
    (u : channel) (hu : localMap k u) : Paid k u d ε := by
  intro b
  let z := fun s ↦ combine (u s) b
  obtain ⟨T,hT,hh⟩ := visit_few k b d h z (xor_local k u hu b)
  have hx := NativeBlock.priced k (fresh k) hp he (visit k b d ∘ z)
    (fun s ↦ visit_size k P b d hd _) T hT (fun s ↦ (hh s).2)
  have hz (s : Ks) : NativeBlock.shortfall k D (T s) = 0 := by
    rw [NativeBlock.shortfall,ite_eq_right (not_lt.mpr (hh s).1)]
  simpa only [Function.comp_apply,visit_error,hz,Finset.expect_const Finset.univ_nonempty,
    add_zero,z] using hx

theorem local_secure (hl : Hard dimension) (P J : Polynomial ℕ) (d : Families)
    (hd : Bounded P d) (h : ∀ᶠ i in atTop, Local i (d i) (J.eval i)) :
    Safe d := by
  obtain ⟨ε,he,hp⟩ := NativeResize.pricing hl (costPoly P) J
  refine safe_of_paid _ he ?_
  filter_upwards [h,hp] with i hi hi'
  have hh := paid_of_local i P (d i) (hd i) hi hi'.1 hi'.2
  exact ⟨hh _ (id_local i),hh _ (false_local i)⟩

end

/-! ## Consequences for observers of the original stored key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Family" => Bits (dimension k) → ViewObserver k
open Parity (combine)

open NativeBlock (Price Few Apart Consistent)
open NativeResize (query query_gate query_fresh query_fair)

open NativeOrientation (pack pack_unpacked)

def restored (d : offer) : Family := fun a Y ↦ d (pack k (Y,a))

theorem restored_size (P : Polynomial ℕ) (d : offer) (hd : Mixture S d (P.eval k)) (a : Ks) :
    Mixture S (restored k d a) ((NativeFlip.cost P).eval k) :=
  NativeFlip.public_gates k P d hd (NativeBias.pattern a)

theorem restored_eq (d : offer) :
    advantage g N pub (fresh k) (showBits k (restored k d) ∘ unpacked k) =
      advantage g N pub (fresh k) d := by
  have he : rawTest (showBits k (restored k d) ∘ unpacked k) = rawTest d := by
    funext X
    change d (pack k (unpacked k (save X))) = _
    rw [pack_unpacked]
    rfl
  change |score realView _ - score zeroView _| = |score realView d - score zeroView d|
  rw [← NativeMeasure.real_law,← NativeMeasure.zero_law,← NativeMeasure.real_law,
    ← NativeMeasure.zero_law]
  simp only [NativeMeasure.law,he]

theorem original_secure (hl : Hard dimension) (P J : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (h : ∀ᶠ i in atTop, Local i (restored i (d i)) (J.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (d i))) := by
  have he := local_secure hl (NativeFlip.cost P) J (fun i ↦ restored i (d i))
    (fun i ↦ restored_size i P (d i) (hd i)) h
  simpa only [Safe,restored_eq] using he

/-- A fixed block and a label on that block, together with every
orientation outside it. -/
def reveal {I : Type} (A : Cells) (L : Ks → I)
    (d : NativeHints.Label k A → I → offer) : Family :=
  fun a ↦ d (NativeHints.record k A a) (L a)

theorem reveal_local {I : Type} [Fintype I] (A : Cells) (ha : D ≤ A.card) (L : Ks → I)
    (d : NativeHints.Label k A → I → offer) {m : ℕ} (hi : Fintype.card I ≤ m) :
    Local k (reveal k A L d) m := by
  refine ⟨fun _ ↦ A,fun _ _ _ ↦ rfl,fun a ↦ ⟨ha,?_⟩⟩
  let C : Set I := {i : I | ∃ c, Apart A a c ∧ L c = i}
  have hc : ∀ i : C, ∃ c, Apart A a c ∧ L c = i.val := fun i ↦ i.property
  choose r hr he using hc
  refine ⟨Finset.univ.image r,Finset.card_image_le.trans ?_,?_⟩
  · rw [Finset.card_univ]
    exact (Fintype.card_le_of_injective (fun x : C ↦ x.val) Subtype.val_injective).trans hi
  intro c h
  let i : C := ⟨L c,c,h,rfl⟩
  refine ⟨r i,Finset.mem_image_of_mem r (Finset.mem_univ i),fun X ↦ ?_⟩
  have hm : NativeHints.record k A c = NativeHints.record k A (r i) := by
    funext j
    have hj := Finset.mem_compl.mp j.property
    exact (h j.val hj).trans (hr i j.val hj).symm
  rw [reveal,reveal,hm,he i]

theorem reveal_secure (hl : Hard dimension) (P J : Polynomial ℕ) (A : NativePivot.Blocks)
    (ha : ∀ᶠ i in atTop, dimension (atRoot i) ≤ (A i).card)
    {I : ℕ → Type} [∀ i, Fintype (I i)] (hi : ∀ᶠ i in atTop, Fintype.card (I i) ≤ J.eval i)
    (L : ∀ i, Bits (dimension i) → I i)
    (d : ∀ i, NativeHints.Label i (A i) → I i → ViewObserver i)
    (hd : ∀ i b c, Mixture (StoredParity.Circuit.wires i) (d i b c) (P.eval i)) :
    Safe (fun i ↦ reveal i (A i) (L i) (d i)) := by
  refine local_secure hl P J _ (fun i _ ↦ hd i _ _) ?_
  filter_upwards [ha,hi] with i ha' hi'
  exact reveal_local i _ ha' _ _ hi'

def first : Cells := Interaction.inside («S» := Finset.univ) (Nat.min_le_right D _)

theorem first_card : (first k).card = min D N := by
  rw [first,Interaction.inside_card,Finset.card_univ,Fintype.card_fin]

theorem first_square : (first k).card^2 ≤ 128000000 * N := by
  have hh : 2 * (first k).card ≤ NativeResize.need k := by
    rw [first_card,NativeResize.need]
    omega
  have hz := (Nat.pow_le_pow_left hh 2).trans (NativeResize.square_need k)
  nlinarith

theorem first_enough : ∀ᶠ i in atTop, dimension (atRoot i) ≤ (first i).card := by
  filter_upwards [NativeResize.fits] with i hi
  rw [first_card]
  have hh := hi.1
  unfold NativeResize.need at hh
  omega

theorem first_secure (hl : Hard dimension) (P J : Polynomial ℕ)
    {I : ℕ → Type} [∀ i, Fintype (I i)] (hi : ∀ᶠ i in atTop, Fintype.card (I i) ≤ J.eval i)
    (L : ∀ i, Bits (dimension i) → I i)
    (d : ∀ i, NativeHints.Label i (first i) → I i → ViewObserver i)
    (hd : ∀ i b c, Mixture (StoredParity.Circuit.wires i) (d i b c) (P.eval i)) :
    Safe (fun i ↦ reveal i (first i) (L i) (d i)) :=
  reveal_secure hl P J first first_enough hi L d hd

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDisclosure
