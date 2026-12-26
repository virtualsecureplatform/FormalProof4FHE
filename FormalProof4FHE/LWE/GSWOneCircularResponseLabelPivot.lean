import FormalProof4FHE.LWE.GSWOneCircularResponseLabelLabels

/-! # Choosing the active row after fixing the responses -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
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
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open SecretCube (Chart rotated move reorder act localGap Ready penalty)
open OrderLabel (visible tail order markAt)
open NativeFixedBody (patch setBody)
open SecretCube (release tags piece)

/-! ## Independence of the chosen active row at a fixed response vector -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "frozen" p:arg y:arg D:arg => NativeFixedBody.test k p y y D
open NativeFixedBody (inserted fixed fixed_eq conditioned)

def residual (s : Ks) (r : Body) (A : Mask) : Body := r - binaryEmbed s ᵥ* A

def change (s : Ks) (r : Body) (p h : Pos) (A : Mask) : Mask :=
  A + patch k p (residual k s r A) - patch k h (residual k s r A)

theorem unchanged (s : Ks) (r : Body) (p h : Pos) (hp : s p = true) (hh : s h = true)
    (A : Mask) :
    residual k s r (change k s r p h A) = residual k s r A := by
  simp only [residual,change,vecMul_sub,vecMul_add,inserted k p s hp,
    inserted k h s hh,add_sub_cancel_right]

theorem pivot (s : Ks) (r : Body) (p h : Pos) (hp : s p = true) (hh : s h = true)
    (F : (Mask) → ℝ) :
    (𝔼 A, F (A + patch k p (r - binaryEmbed s ᵥ* A))) =
      𝔼 A, F (A + patch k h (r - binaryEmbed s ᵥ* A)) := by
  have hl : Function.LeftInverse (change k s r h p) (change k s r p h) := by
    intro A
    rw [change,unchanged k s r p h hp hh,change]
    abel
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hl.injective)
  refine Fintype.expect_equiv e _ _ ?_
  intro A
  change F (A + patch k p (residual k s r A)) =
    F (change k s r p h A + patch k h (residual k s r (change k s r p h A)))
  rw [unchanged k s r p h hp hh,change,sub_add_cancel]

theorem fixed_pivot (s : Ks) (p h : Pos) (hp : s p = true) (hh : s h = true)
    (D : offer) (v y : Body) :
    fixed k p D s v y y = fixed k h D s v y y := by
  rw [fixed_eq,fixed_eq]
  refine congrArg (expectation _) (funext fun e ↦ ?_)
  have he (A : Mask) : y - (binaryEmbed s ᵥ* A + v + e) =
      (y - v - e) - binaryEmbed s ᵥ* A := by abel
  simp only [he]
  exact pivot k s (y-v-e) p h hp hh (fun A ↦ NativeHints.response k D A y)

noncomputable def gap (s : Ks) (D : offer) :=
  |run (fresh k) s (mark s) (rawTest D) - run (fresh k) s 0 (rawTest D)|

theorem phases (s : Ks) (D : offer) : gap k s D =
    |observeBody k D s (offset s (mark s)) - observeBody k D s 0| := by
  rw [gap,NativeParity.offset_run (fresh k) s (mark s),RowSwap.interpret,RowSwap.interpret]
  rfl

theorem change_pivot (s : Ks) (p h : Pos) (hp : s p = true) (hh : s h = true)
    (D : offer) (y : Body) :
    gap k s (frozen p y D) = gap k s (frozen h y D) := by
  rw [phases,phases]
  exact congrArg₂ (fun a b : ℝ ↦ |a-b|) (fixed_pivot k s p h hp hh D _ y)
    (fixed_pivot k s p h hp hh D _ y)

theorem average (s : Ks) (p : Pos) (hp : s p = true) (D : offer) :
    gap k s D ≤ 𝔼 y, gap k s (frozen p y D) := by
  have he (v : Body) : observeBody k D s v =
      𝔼 y, observeBody k (frozen p y D) s v := by
    simpa only [add_zero,NativeFixedBody.fixed] using conditioned k p s hp v 0 D
  simp only [phases]
  rw [he (offset s (mark s)),he 0,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Choosing an active row after fixing all responses -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))

local notation "frozen" p:arg y:arg D:arg => NativeFixedBody.test k p y y D
local notation "irow" a:arg j:arg t:arg => L (a,Fin.succ j,t)
/-- A fixed response is reached by adjusting any active row. -/
noncomputable def fixAt (s : Ks) (y : Body) (D : offer) : offer :=
  if h : ∃ p, s p = true then frozen (Classical.choose h) y D else D

theorem integrate (s : Ks) (D : offer) :
    gap k s D ≤ 𝔼 y, gap k s (fixAt k s y D) := by
  by_cases h : ∃ p, s p = true
  · simp only [fixAt,dite_eq_left h]
    exact average k s _ (Classical.choose_spec h) D
  simp only [fixAt,dite_eq_right h,Finset.expect_const Finset.univ_nonempty,le_refl]

theorem active (s : Ks) (hs : Ready (tail L) s) (a : Fin u) :
    ∃ (j : Fin l) (t : Bool), s (irow a j t) = true := by
  by_contra hh
  apply hs a
  funext j
  have he (t : Bool) : s (irow a j t) = false := by
    exact Bool.eq_false_iff.mpr (fun h ↦ hh ⟨j,t,h⟩)
  change (s (irow a j false) ^^ s (irow a j true)) = false
  rw [he,he]
  rfl

theorem eligible (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (s : Ks) (hs : Ready (tail L) s) (v : Body) (hc : Reads k L b v D) :
    ∃ E : offer, Mixture S E ((NativeFixedBody.budget P).eval k) ∧
      OrderLabel.Reads k L (2*b^2) E ∧ gap k s (fixAt k s v D) = gap k s E := by
  by_cases hu : Nonempty (Fin u)
  · let a := Classical.choice hu
    obtain ⟨j,t,ht⟩ := active k L s hs a
    have he : ∃ p, s p = true := ⟨_,ht⟩
    refine ⟨_,NativeFixedBody.gates k P D hd (irow a j t) v v,reads k L a j t v D hc,?_⟩
    rw [fixAt,dite_eq_left he]
    exact change_pivot k s _ _ (Classical.choose_spec he) ht D v
  have he : ∀ E : offer, OrderLabel.Reads k L (2*b^2) E := by
    obtain ⟨H,_⟩ := hc
    have hb := (H 0 (fun _ ↦ false)).isLt
    have hn : 0 < b := by omega
    refine fun E ↦ ⟨fun _ _ ↦ ⟨0,by positivity⟩,?_⟩
    intro X Y hr _
    have hh : tags k L X = tags k L Y := funext fun i ↦ (hu ⟨i⟩).elim
    rw [SecretCube.complete k L X Y hr hh]
  refine ⟨_,?_,he (fixAt k s v D),rfl⟩
  unfold fixAt
  split
  · exact NativeFixedBody.gates k P D hd _ v v
  obtain ⟨I,hI,p,f,hp,h1,hg,ht⟩ := hd
  exact ⟨I,hI,p,f,hp,h1,fun i ↦ (hg i).budget (by
    rw [NativeFixedBody.budget_eval]; exact Nat.le_add_left _ _),ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseLabel
