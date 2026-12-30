import FormalProof4FHE.LWE.GSWOneCircularGroupPadDisclosure

/-! # Fresh GSW encryption of dependent messages with a small hidden set -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)

open Tangent.Clique.Direct

open StoredPad (atKey)

open Restriction (Masks)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open IntervalCover.Circuit.Gates
open StoredParity.Circuit.Correction.Worst.Padding

/-! ## Direct sampling of a stored GSW key with dependent controls -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "M" => count k
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)

/-- All public and control columns are sampled together under one secret. -/
def programmed (x : Ks → Ks) : ProbComp (StoredView g N pub) := do
  let s ← $ᵗ Ks
  let A ← $ᵗ Masks q N M
  let e ← ProbComp.sampleIID M µ
  pure (storeTranscript g (freshTranscript (jointLayout g N pub)
    (binaryEmbed s) (jointMessages g (x s)) A e))

theorem result (x : Ks → Ks) (F : offer) :
    score (programmed k x) F = 𝔼 s, atKey k F s (x s) := by
  rw [score,programmed,bind_assoc,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [atKey,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,
    Complement.mark,liftObserver]
  rfl

theorem self (F : offer) : score (programmed k id) F = score realView F := by
  rw [result,Complement.real_score]
  rfl

def off : Ks := fun _ ↦ false

theorem empty : stamp g pub (off k) = 0 := by
  have hm : jointMessages g (p := pub) (off k) = 0 := by
    funext c
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) c <;>
      simp [jointMessages,selfKeyMessages,binaryEmbed,off] <;> rfl
  rw [stamp,hm]
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (funext fun j ↦ ?_)
  · change (if _ then (0 : R) * _ else 0) = (0 : R)
    simp
  · change (if _ then (0 : R) * _ else 0) = (0 : R)
    simp

theorem zero (F : offer) : score (programmed k (fun _ ↦ off k)) F = score zeroView F := by
  rw [result,Complement.zero_score]
  have he : Complement.mark g pub F (off k) = liftObserver g N pub F := by
    funext X
    simp only [Complement.mark,empty,add_zero]
  simp only [atKey,he]

noncomputable def distance (F : offer) (x : Ks → Ks) :=
  |score (programmed k x) F - score zeroView F|

theorem unchanged (F : offer) : distance k F id = adv F := by
  rw [distance,self,advantage]
  rfl

end

/-! ## Controls selected by a set of secret positions or by a query procedure -/

section
variable {n : ℕ} {α : Type}

theorem positions (T : Finset (Fin n)) (z : Bits n → α)
    (h : ∀ s r, (∀ i ∈ T, s i = r i) → z s = z r) : Queries 1 T.card z := by
  induction T using Finset.induction_on generalizing z with
  | empty =>
    refine Queries.stop (Finset.card_le_one.mpr ?_)
    intro a ha b hb
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hb
    exact h s r (by simp)
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    let C := fun (b : Bool) (s : Bits n) ↦ z (Function.update s i b)
    refine Queries.next (single i) (constant _ false) C (fun s ↦ by simp [C]) fun b ↦ ?_
    apply ih
    intro s r he
    refine h _ _ fun j hj ↦ ?_
    by_cases hij : j = i
    · subst j; simp
    simp only [Function.update_of_ne hij]
    exact he j ((Finset.mem_insert.mp hj).resolve_left hij)

end

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "wire" => StoredParity.Circuit.wires k

theorem compare {p l a : ℕ} {ε : ℝ} (hu : Uniform k p l a ε) (F : offer)
    (hf : Mixture wire F a) (x : Ks → Ks) (hx : Reads k p l x) :
    distance k F x ≤ ε + ε := by
  have step (g : Ks → Ks) :
      |score (programmed k (g ∘ x)) F - score fair F| ≤ ε := by
    rw [result]
    conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score fair F)]
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (hu hx (fun _ ↦ F) g (fun _ ↦ hf))
  rw [distance,← zero]
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add (step id)
    ((abs_sub_comm _ _).le.trans (step (fun _ ↦ off k))))

def Partial (p l : ℕ) (x : Ks → Ks) :=
  ∃ t, t ≤ N ∧ aux k ≤ (p+1)*(N-t) ∧ Queries l t x

/-- All coordinates in T are encrypted under the full secret. Other positions
carry an arbitrary fixed message. The same-key public rows are present. -/
def retain (T : Finset (Fin N)) (c s : Ks) : Ks :=
  fun i ↦ if i ∈ T then s i else c i

theorem subset {p : ℕ} (T : Finset (Fin N)) (c : Ks) (h : aux k ≤ (p+1)*(N-T.card)) :
    Partial k p 1 (retain k T c) := by
  refine ⟨T.card,by simpa using (Finset.card_le_univ T),h,positions T _ ?_⟩
  intro s r hs
  funext i
  by_cases hi : i ∈ T
  · simp [retain,hi,hs i hi]
  simp [retain,hi]

end

/-! ## Security for any set of retained coordinates and the remaining comparison -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

abbrev Messages := ∀ i, Bits (dimension i) → Bits (dimension i)
abbrev Positions := ∀ i, Finset (Fin (dimension i))

theorem messages (hl : regular) (p : ℕ) (P L : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (x : Messages) (hx : ∀ᶠ i in atTop, Partial i p (L.eval i) (x i)) :
    negligible (fun i ↦ ENNReal.ofReal (distance i (F i) (x i))) := by
  obtain ⟨ε,he,hε⟩ := uniform hl p P L
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hx,hε] with i hi hu
  obtain ⟨t,ht,hn,hq⟩ := hi
  exact ENNReal.ofReal_le_ofReal (compare i hu.1 (F i) (hf i) (x i)
    ⟨dimension i-t,hn,original hq (by omega)⟩)

theorem coordinates (hl : regular) (p : ℕ) (P : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (T : Positions) (c : ∀ i, Bits (dimension i))
    (ht : ∀ᶠ i in atTop, aux i ≤ (p+1)*(dimension i-(T i).card)) :
    negligible (fun i ↦ ENNReal.ofReal (distance i (F i) (retain i (T i) (c i)))) := by
  refine messages hl p P 1 F hf (fun i ↦ retain i (T i) (c i)) ?_
  filter_upwards [ht] with i hi
  rw [Polynomial.eval_one]
  exact subset i (T i) (c i) hi

noncomputable def remaining (k : ℕ) (F : ViewObserver k) (x : Bits (dimension k) → Bits (dimension k)) :=
  |score (programmed k id) F - score (programmed k x) F|

theorem remainder (hl : regular) (p : ℕ) (P L : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (x : Messages) (hx : ∀ᶠ i in atTop, Partial i p (L.eval i) (x i)) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (remaining i (F i) (x i))) := by
  refine ActiveSet.negligible_iff (messages hl p P L F hf x hx) (Eventually.of_forall fun i ↦ ?_)
  rw [← unchanged,remaining,distance,distance]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupPad
