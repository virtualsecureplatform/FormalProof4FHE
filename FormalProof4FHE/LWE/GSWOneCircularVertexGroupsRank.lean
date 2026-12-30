import FormalProof4FHE.LWE.GSWOneCircularGroupedLWESecurity

/-! # Rank of a reader on groups of vertex bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexGroups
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
open FreeSet (aux index)
open IntervalTriangle (Table signals)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Sketch (accept)

open PairSyndrome (cut)
open SignedError (symmetric)

open SingleHint (answer hidden)
open VertexMessage (flip)

open Restriction (join)
open VertexPad (Fits)
open HintRank (dimensionOf)

/-! ## Fixed hints and groups of free vertex bits -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "S" => signals k
local notation "ideal" => ($ᵗ Table k)
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "FunctionOf" => Table k → ℝ
local notation "Form" u:arg => Bits u → Bits (aux k)

def Valid {u : ℕ} (H : Form u) := ∀ x : Ks,
  ∃ (v : ℕ) (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (b : Bits u → Bits v)
    (σ : Equiv.Perm (Bits u)), GroupedLWE.Unary b ∧
      ∀ z, flip k x (H z) = join e Bool (σ z,b (σ z))

def Bound (u p : ℕ) (δ : ℝ) :=
  ∀ H : Form u, Valid k H → ∀ F : Test, Mixture S F p →
    ∀ x : Ks, (𝔼 z, |answer k (flip k x (H z)) (cut k x) F - score ideal F|) ≤ δ

noncomputable def reaction (D : Joint) (h : Ks) : FunctionOf := fun X ↦ accept (D h X)

noncomputable def response (x h : Ks) (F : Test) :=
  answer k (flip k x h) (cut k x) F - score ideal F

noncomputable def risk (x : Ks) (D : Joint) (h : Ks) := |response k x h (D h)|

noncomputable def loss (D : Joint) := 𝔼 x, 𝔼 h, risk k x D h

theorem law (D : Joint) :
    VertexPad.real k D = 𝔼 x, 𝔼 h, answer k (flip k x h) (cut k x) (D h) := by
  rw [VertexPad.real,Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ ↦ Fintype.expect_equiv (flip k x) _ _ fun s ↦ ?_
  have hx : flip k s x = flip k x s := by funext i; simp [VertexMessage.flip,Bool.xor_comm]
  have he : flip k x (flip k x s) = s := (flip k x).left_inv s
  rw [he,hx]

theorem compare (D : Joint) : VertexPad.loss k D ≤ loss k D := by
  unfold VertexPad.loss loss
  rw [law]
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (VertexPad.uniform k D)]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  rw [VertexPad.uniform,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

theorem lwe (u : ℕ → ℕ) (hl : OuterLWE.Secure index u) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, Bound i (u i) (P.eval i) (δ i) := by
  obtain ⟨δ,hn,hc⟩ := GroupedLWE.family _ hl P
  refine ⟨δ,hn,fun i H h F hf x ↦ ?_⟩
  obtain ⟨v,e,b,σ,hb,he⟩ := h x
  refine le_trans ?_ (hc i v e b hb F hf (hidden i (cut i x)))
  apply le_of_eq
  refine Fintype.expect_equiv σ _ _ fun z ↦ ?_
  rw [he,SingleHint.formula]

/-! ## Rank of the reader as the group bits vary -/

section
variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "ideal" => ($ᵗ Table k)
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "FunctionOf" => Table k → ℝ
local notation "Form" u:arg => Bits u → Bits (aux k)

variable {u : ℕ}

def inputLaw (x h : Ks) :=
  (fun X ↦ X + hidden k (cut k x)) <$> Tangent.Twin.fixed sym n (flip k x h)

noncomputable def integrate (x : Ks) (H : Form u) :
    (FunctionOf) →ₗ[ℝ] (Bits u → ℝ) where
  toFun F y := expectation (inputLaw k x (H y)) (fun X ↦ F X) - expectation ideal (fun X ↦ F X)
  map_add' F G := by
    funext y
    simp only [Pi.add_apply,expectation_add]
    abel
  map_smul' a F := by
    funext y
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,expectation_const_mul,mul_sub]

noncomputable def panel (x : Ks) (D : Joint) (H : Form u) (z y : Bits u) :=
  response k x (H y) (D (H z))

noncomputable def rank (D : Joint) (H : Form u) :=
  dimensionOf (reaction k D ∘ H)

theorem test_rank (x : Ks) (D : Joint) (H : Form u) :
    dimensionOf (panel k x D H) ≤ rank k D H := by
  have he : panel k x D H = integrate k x H ∘ (reaction k D ∘ H) := by
    funext z y
    change _ = expectation (inputLaw k x (H y)) (reaction k D (H z)) -
      expectation ideal (reaction k D (H z))
    simp only [panel,reaction,response,inputLaw,answer,score,map_eq_bind_pure_comp,Function.comp_apply,
      Span.bind_E,expectation_pure,PartialSearch.event]
    rfl
  rw [he]
  exact HintRank.compose _ _

theorem diagonal (x : Ks) {D : Joint} {p : ℕ} (hd : Fits k D p)
    {δ : ℝ} (hδ : 0 ≤ δ) (hb : Bound k u p δ) {H : Form u} (hh : Valid k H) :
    (𝔼 z, risk k x D (H z)) ≤ (rank k D H : ℝ) * δ := by
  refine le_trans (HintRank.diagonal (panel k x D H) (δ := δ) ?_)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast test_rank k x D H) hδ)
  exact fun z ↦ hb H hh _ (hd (H z)) x

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexGroups
