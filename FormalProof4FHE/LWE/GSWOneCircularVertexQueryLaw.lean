import FormalProof4FHE.LWE.GSWOneCircularAnchorHintSecurity

/-! # Guessing balanced predicates from a list of relative hints -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexQuery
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
open Sketch (accept)

open PairSyndrome (hint cut)
open SignedError (symmetric)

open SingleHint (decode)

open VertexPad (Fits aligned)

open HintAgreement (conditional)

/-! ## Testing a predicate with the compressed vertex hint -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "Predicate" => Bits (aux k) → Bool
local notation "ListAt" l:arg => Fin l → Bits (Nat.choose (aux k) 2)
local notation "Menu" l:arg => Bits (aux k) → Fin l → Bits (Nat.choose (aux k) 2)

def check (b : Predicate) (D : Joint) : Joint := fun h ↦ HintVote.orient (b h) (D h)

noncomputable def success (b : Predicate) (D : Joint) := VertexPad.real k (check k b D)

theorem score_at (b : Predicate) (D : Joint) (h : Ks) :
    score quad (aligned k (check k b D) h) =
      HintVote.direct (b h) (conditional k (cut k h) (D h)) := by
  have he : aligned k (check k b D) h = HintVote.orient (b h)
      (D h ∘ (decode k (cut k h)).symm) := by
    unfold aligned check
    cases b h <;> rfl
  rw [he,HintVote.decision]
  rfl

variable {l : ℕ}

def Lists (b : Predicate) (A : Menu l) :=
  ∀ h, cut k h ∈ Set.range (A h) ↔ b h = true

def query (A : Menu l) := (fun h ↦ (cut k h,A h)) <$> ($ᵗ Ks)

def only (A : Menu l) (D : Joint) := ∀ h z, A h = A z → D h = D z

theorem identity {b : Predicate} {A : Menu l} (he : Lists k b A)
    (D : (ListAt l) → Table k → ProbComp Bool) :
    success k b (D ∘ A) = HintLists.success k (query k A) D := by
  rw [success,VertexPad.law,HintLists.success,query,
    map_eq_bind_pure_comp,Span.bind_E,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  rw [Function.comp_apply,expectation_pure,score_at]
  change HintVote.direct (b h) (conditional k (cut k h) (D (A h))) =
    HintLists.win k (cut k h) (A h) (D (A h))
  simp only [HintLists.win,he h,HintVote.direct]

theorem circuit (b : Predicate) {D : Joint} {a : ℕ} (hd : Fits k D a) :
    Fits k (check k b D) (a+1) := fun _ ↦ HintVote.direction _ (hd _)

end

/-! ## Balanced predicates with a bound on disclosure -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "ideal" => ($ᵗ Table k)
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "Predicate" => Bits (aux k) → Bool
local notation "Menu" l:arg => Bits (aux k) → Fin l → Bits (Nat.choose (aux k) 2)

variable {l : ℕ}

def Balanced (b : Predicate) (A : Menu l) :=
  ∃ σ : Equiv.Perm (Ks), ∀ h, A (σ h) = A h ∧ b (σ h) = !(b h)

theorem uniform {b : Predicate} {A : Menu l} (hb : Balanced k b A)
    {D : Joint} (hd : only k A D) :
    VertexPad.uniform k (check k b D) = 1/2 := by
  obtain ⟨σ,h⟩ := hb
  let f (z : Ks) := score ideal (check k b D z)
  have he (z : Ks) : f z + f (σ z) = 1 := by
    simp only [f,check,(h z).2,hd _ _ (h z).1,HintVote.decision]
    cases b z <;> simp [HintVote.direct]
  have hm : (𝔼 z, f (σ z)) = 𝔼 z, f z := Fintype.expect_equiv σ _ _ fun _ ↦ rfl
  have ha : (𝔼 z, (f z + f (σ z))) = 1 := by
    simp only [he,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_add_distrib,hm] at ha
  change (𝔼 z, f z) = 1/2
  linarith

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Option (Fin u))

def Depends (A : Menu l) :=
  ∀ h z, VertexGroups.record k e p h = VertexGroups.record k e p z → A h = A z

theorem records (b : Predicate) {A : Menu l} {D : Joint} (hd : only k A D)
    (he : Depends k e p A) : VertexGroups.Records k e p (check k b D) 2 := by
  let z : Bits u := fun _ ↦ false
  let m : Bool ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  refine ⟨fun h ↦ m (b h),fun y a X ↦ accept (HintVote.orient (m.symm a)
    (D (VertexGroups.group k e p y z)) X),fun h ↦ ?_⟩
  have hh : D (VertexGroups.group k e p (VertexGroups.record k e p h) z) = D h :=
    hd _ _ (he _ _ (VertexGroups.known k e p _ _))
  simp only [Equiv.symm_apply_apply,hh]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexQuery
