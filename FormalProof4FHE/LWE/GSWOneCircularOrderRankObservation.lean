import FormalProof4FHE.LWE.GSWOneCircularOrderRankMatch

/-! # Matching the stored observations with the public columns fixed -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderRank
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

open NativeFixedBody (patch setBody)
open ResponseLabel (gap fixAt)
open RowSwap (active two_stages mix_same mix_zero)

/-! ## Hardwiring the row orders and the response shift -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Body" => Correction.Affine.Body k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

local notation "Orders" => Fin (count k) → Equiv.Perm (Fin (dimension k))
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

def ordered (D : offer) (π : Orders) : offer :=
  D ∘ (fun X ↦ save (reroute π (readRaw X)))

theorem ordered_test (D : offer) (π : Orders) :
    rawTest (ordered k D π) = (rawTest D) ∘ reroute π := by
  funext X
  simp only [ordered,liftObserver,Function.comp_apply,unpack,readView_storeTranscript]

theorem ordered_size (D : offer) (hd : Mixture S D b) (π : Orders) :
    Mixture S (ordered k D π) b := by
  let G := fun X : O ↦ save (reroute π (readRaw X))
  have hp : pull G S ⊆ S := by
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    obtain ⟨j,hj⟩ := @signals N M q W π _
      (show bit i ∘ reroute π ∈ pull (reroute π) (batch q N M W) from ⟨_,⟨i,rfl⟩,rfl⟩)
    refine ⟨_,⟨j,rfl⟩,?_⟩
    funext X
    simp only [Function.comp_apply,G,readView_storeTranscript,hj]
    rfl
  obtain ⟨I,hI,μ,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,μ,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := Builds.series (.wires hp) ((hc i).subst G)
  rw [zero_add,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  exact hg

noncomputable def test (D : offer) (z : Body) (π : Orders) : offer :=
  shifted k (ordered k D π) (0,z)

theorem material (D : offer) (z : Body) (π : Orders) (s x : Ks)
    (h : ∀ j i, x (π j i) = s i) :
    observe k (test k D z π) x (blank k) = run (fresh k) s (0,z) (rawTest D) := by
  rw [test,shift_blank,← fixed π (fresh k) s x h z,← ordered_test]
  exact RowSwap.interpret k x z (ordered k D π)

theorem blank_score (D : offer) (z : Body) (π : Orders) :
    score idealView (test k D z π) = score fair (rawTest D) := by
  rw [test,shift_ideal,← independent π (rawTest D),← ordered_test]
  simp only [score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]
  rfl

end

/-! ## The response matrix at fixed public masks and fixed bodies -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Pos" => Fin (dimension k)
local notation "Orders" => Fin (count k) → Equiv.Perm (Fin (dimension k))
local notation "quota" => NativeHints.budget k
local notation "frozen" p:arg v:arg D:arg => NativeFixedBody.test k p v v D
local notation "blockTest" D:arg y:arg => combined k (active k) D y
local notation "select" X:arg Y:arg => Affine.Digits.Splice.select k (active k) X Y
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
open NativeShift (shifted shift_blank shift_ideal shifted_gates)

local notation "Plan" => Bits (dimension k) → Fin (count k) → Equiv.Perm (Fin (dimension k))
local notation "focus" p:arg v:arg D:arg Y:arg => blockTest (frozen p v D) Y
local notation "adjust" p:arg v:arg X:arg => ((X).1 + patch k p (v-(X).2))

/-- The columns are the control-mask orders, indexed by binary strings.
Only the public part of B is used. -/
noncomputable def table (D : offer) (v : Body) (B : Mask) (π : Plan) :
    Matrix Mask Ks ℝ :=
  Matrix.of fun A x ↦ accept (rawTest D) (select (rows (π x) A,v) (B,v))

def Fits (D : offer) (v : Body) :=
  ∀ (B : Mask) (s : Ks), ∃ π : (Plan),
    (∀ x j, π x j (anchor k s) = anchor k s) ∧
    (∀ x, label k s = label k x → ∀ j i, x (π x j i) = s i) ∧
    (table k D v B π).rank ≤ quota

theorem patch_pair (p : Pos) (v : Body) (π : Orders) (hp : ∀ j, π j p = p)
    (X Y : Obs) :
    setBody k p v v (select (reroute π X) Y) =
      select (rows π (adjust p v X),v) (adjust p v Y,v) := by
  apply Prod.ext
  · refine Matrix.ext fun i j ↦ ?_
    have he : π j i = p ↔ i = p := by rw [← (π j).injective.eq_iff (a := i) (b := p),hp]
    have ha (A : Mask) : rows π A i j = A (π j i) j := rfl
    cases hj : active k j <;>
      simp [setBody,Affine.Digits.Splice.select,patch,hj,ha,reroute,Pi.single_apply,he]
  funext j
  simp [setBody,Affine.Digits.Splice.select]

theorem value (D : offer) (p : Pos) (v : Body) (Y : O)
    (z : Body) (π : Orders) (hp : ∀ j, π j p = p) (X : Obs) :
    test k (focus p v D Y) z π (save X) =
      (rawTest D) (select (rows π (adjust p v (X+(0,z))),v)
        (adjust p v (readRaw Y),v)) := by
  simp only [test,NativeShift.shifted,ordered,Function.comp_apply,combined,NativeAux.combine,
    NativeFixedBody.test,liftObserver,unpack,readView_storeTranscript,patch_pair k p v π hp]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderRank
