import FormalProof4FHE.LWE.GSWOneCircularSignedErrorSecurity

/-! # One affine batch, its binary linear hint and the reversible decoder -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SingleHint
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
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open Sketch (accept)
open TapePrivacy (maskMean)

open PairSyndrome (offset hint cut pad)
open SignedError (act signs turn symmetric)

/-! ## One affine batch and a reversible binary hint decoder -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Z" => IntervalOrdinary.correction k
local notation "g" => PairSyndrome.halfStep k

/-- A private auxiliary bit t per pair enters with a fixed public coefficient. -/
def hidden (t : Rows) : Tr := (0,g • binaryEmbed t)

def decode (h : Rows) : Equiv.Perm (Tr) := turn h (offset k h)

def shiftBack (h : Rows) : Tr := SignedError.change h (-(offset k h))

theorem sign_add (h : Rows) (A B : Tr) :
    SignedError.change h (A+B) = SignedError.change h A + SignedError.change h B := by
  apply Prod.ext
  · ext i j
    simp only [SignedError.change,SignedError.columns,Prod.fst_add,of_apply,Matrix.add_apply]
    cases h j <;> simp [act,add_comm]
  funext j
  simp only [SignedError.change,signs,Prod.snd_add,Pi.add_apply]
  cases h j <;> simp [act,add_comm]

theorem invert (h : Rows) (X : Tr) :
    (decode k h).symm X = turn h (shiftBack k h) X := by
  apply (decode k h).injective
  rw [Equiv.apply_symm_apply]
  change X = SignedError.change h
    (SignedError.change h X + SignedError.change h (-offset k h)) + offset k h
  rw [← sign_add,SignedError.inv h,add_assoc,neg_add_cancel,add_zero]

theorem act_bit (r t : Bool) :
    act r (g * (if t then 1 else 0)) + g * (if r then 1 else 0) =
      g * (if r ^^ t then 1 else 0) := by
  cases r <;> cases t <;> simp [act]

theorem bit (h t : Rows) :
    SignedError.change h (hidden k t) + offset k h = offset k (Parity.combine h t) := by
  apply Prod.ext
  · ext i j
    simp only [SignedError.change,SignedError.columns,Prod.fst_add,of_apply,Matrix.add_apply,
      hidden,offset,Matrix.zero_apply]
    cases h j <;> simp [act]
  funext j
  exact act_bit k (h j) (t j)

theorem unpad (s : Ks) (t : Rows) : Parity.combine (hint k s t) t = cut k s := by
  funext c
  change ((t c ^^ cut k s c) ^^ t c) = cut k s c
  cases t c <;> cases cut k s c <;> rfl

theorem decode_true (s : Ks) (t : Rows) (X : Tr) :
    decode k (hint k s t) (X + hidden k t) =
      SignedError.change (hint k s t) X + offset k (cut k s) := by
  change SignedError.change (hint k s t) (X + hidden k t) + offset k (hint k s t) = _
  rw [sign_add,add_assoc,bit,unpad]

theorem true_tag (s : Ks) : ProjectedTags.phase s (offset k (cut k s)) = Z s := by
  let t : Rows := fun _ ↦ false
  have he := PairSyndrome.matches_key k s t
  rw [PairSyndrome.alternate] at he
  have hp : pad k (hint k s t) t = cut k s := by funext c; simp [pad,hint,t]
  rw [hp] at he
  exact he

end

/-! ## Exact joint law for the noisy affine samples and their linear hint -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "Test" => Table k → ProbComp Bool
local notation "χ" => narrow (FreeSet.index k)
local notation "ideal" => ($ᵗ Table k)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))
local notation "Joint" => Bits (Nat.choose (aux k) 2) → Table k → ProbComp Bool
local notation "g" => PairSyndrome.halfStep k
local notation "trialS" s:arg => Tangent.Twin.fixed (symmetric (narrow (FreeSet.index k)))
  (Nat.choose (aux k) 2) s
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

/-- At fixed s and t, sample a single ordinary batch and add g times each t bit. -/
noncomputable def answer (s : Ks) (t : Rows) (F : Test) :=
  score (trialS s) (fun X ↦ F (X + hidden k t))

noncomputable def real (D : Joint) := 𝔼 s, 𝔼 t, answer k s t (D (hint k s t))

noncomputable def blind (D : Joint) := 𝔼 h, 𝔼 t, 𝔼 s, answer k s t (D h)

noncomputable def uniform (D : Joint) := 𝔼 h, score ideal (D h)

def read (F : Test) : Joint := fun h ↦ F ∘ decode k h

def aligned (D : Joint) : Joint := fun h ↦ D h ∘ (decode k h).symm

theorem restore (D : Joint) (h : Rows) : read k (aligned k D h) h = D h := by
  funext X
  simp [read,aligned]

theorem formula (F : Test) (s : Ks) (t : Rows) :
    answer k s t F =
      expectation both fun f ↦ maskMean s (f + ProjectedTags.phase s (hidden k t)) F := by
  unfold answer score
  rw [PartialSearch.event]
  exact HintBatches.fixed sym s (hidden k t) fun X ↦ accept (F X)

theorem sign_invariant (r : Rows) (F : Test) (s : Ks) :
    score (trialS s) (F ∘ turn r (offset k (cut k s))) = score (given sym Z s) F := by
  let G := F ∘ turn r (offset k (cut k s))
  have h := HintBatches.fixed sym s (0 : Tr) (fun X ↦ accept (G X))
  simp only [add_zero, show ProjectedTags.phase s (0 : Tr) = 0 by
    simp [ProjectedTags.phase]] at h
  rw [TapePrivacy.score_eq]
  change score (trialS s) G = _
  unfold score
  rw [PartialSearch.event]
  refine h.trans ?_
  change (expectation both fun f ↦ maskMean s f G) = _
  simp only [G,SignedError.shift,true_tag]
  exact SignedError.symmetric_sample χ r fun f ↦ maskMean s (f + Z s) F

theorem exact (F : Test) (s : Ks) (t : Rows) :
    answer k s t (read k F (hint k s t)) = score (given sym Z s) F := by
  unfold answer read
  simp only [Function.comp_apply,decode_true]
  exact sign_invariant k (hint k s t) F s

theorem true_law (D : Joint) :
    real k D = 𝔼 h, score quad (aligned k D h) := by
  simp only [real,FirstParity.marginal]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [← PairSyndrome.fresh k s (fun h ↦ score (given sym Z s) (aligned k D h))]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  rw [← exact k (aligned k D (hint k s t)) s t,restore]

theorem exact_reader (F : Test) : real k (read k F) = score quad F := by
  simp only [real,exact,Finset.expect_const Finset.univ_nonempty,FirstParity.marginal]

end

end FormalProof4FHE.LWE.GSWOneCircular.SingleHint
