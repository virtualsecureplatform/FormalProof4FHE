import FormalProof4FHE.LWE.GSWOneCircularVertexMessageTable

/-! # Ordinary LWE for rerouted messages and the genuine comparison -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexMessage
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalOrdinary (Readers Efficient)
open NativeBias (iid_average)

open SampleMix (fixed)
open SignedError (symmetric)

open UnaryHint (Unary outside)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## Ordinary binary LWE for fixed and rerouted messages -/

section
local notation "ctrl" i:arg a:arg F:arg => Mixture (IntervalTriangle.signals i) F a
variable (D : ℕ → ℕ)
local notation "Frame" i:arg v:arg => Fin (D i) ⊕ Fin v ≃ Fin (aux i)
local notation "Words" i:arg => Bits (Nat.choose (aux i) 2)
local notation "Message" i:arg => Bits (aux i) → Bits (aux i)
local notation "Test" i:arg => Table i → ProbComp Bool

theorem family (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i v) (a : Words i) (f : Message i),
        (∀ b, Unary i e b (bits i a f)) → ∀ F : Test i, ctrl i (P.eval i) F →
          (𝔼 s, gap i a F s (f s)) ≤ δ i := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index D hl
    (queryPoly (FirstMask.budget (FirstMask.budget P)))
  refine ⟨δ,hn,fun i _ e a f hf F hF ↦ ?_⟩
  rw [BlockLWE.split e]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  rw [split]
  exact UnaryHint.finite i e b _ (hf b) (SingleHint.build i P hF) _ (hc i)

theorem reroute (hl : OuterLWE.Secure FreeSet.index D) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i v, ∀ (e : Frame i v) (π : Fin (aux i) → Fin (aux i)) (p : Fin (aux i) → Bool → Bool),
        (∀ j, j ∉ outside i e → π j ∈ outside i e) → ∀ F : Test i, ctrl i (P.eval i) F →
          (𝔼 s, gap i (choice i e) F s (route i π p s)) ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := family D hl P
  exact ⟨δ,hn,fun i v e π p hπ F hF ↦ hc i v e _ _ (fun b ↦ routing i e b π p hπ) F hF⟩

theorem fixed (hl : OuterLWE.Secure FreeSet.index FreeSet.aux) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ (a : Words i) (r : Bits (aux i)), ∀ F : Test i, ctrl i (P.eval i) F →
          (𝔼 s, gap i a F s r) ≤ δ i := by
  obtain ⟨δ,hn,hc⟩ := family _ hl P
  refine ⟨δ,hn,fun i a r F hF ↦ ?_⟩
  let e : Fin (aux i) ⊕ Fin 0 ≃ Fin (aux i) :=
    Fintype.equivOfCardEq (by simp)
  exact hc i 0 e a _ (fun b ↦ constant i e b a r) F hF

end

/-! ## Comparison to a distribution on binary vertex messages -/

section

variable (k : ℕ)
local notation "d" => aux k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "Msg" => Bits (aux k) → Bits (aux k)

noncomputable def mean (a : Rows) (f : Msg) (F : Test) :=
  𝔼 s, score (sample k a s (f s)) F

noncomputable def value (a : Rows) (μ : ProbComp (Msg)) (F : Test) :=
  expectation μ fun f ↦ mean k a f F

theorem self (a : Rows) (F : Test) :
    mean k a id F = score quad F := by
  simp only [mean,id_eq,identical,FirstParity.marginal]

theorem limit (a : Rows) (μ : ProbComp (Msg)) (F : Test) {δ : ℝ}
    (h : ∀ f ∈ support μ, (𝔼 s, gap k a F s (f s)) ≤ δ) :
    |value k a μ F - score coin F| ≤ δ := by
  unfold value
  conv_lhs => rhs; rw [← expectation_const μ (score coin F)]
  refine iid_average _ _ _ fun f hf ↦ ?_
  unfold mean
  conv_lhs => rhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score coin F)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (h f hf)

def Valid (u : ℕ) (a : Rows) (μ : ProbComp (Msg)) :=
  ∀ f ∈ support μ, ∃ (v : ℕ) (e : Fin u ⊕ Fin v ≃ Fin (aux k)),
    ∀ b, Unary k e b (bits k a f)

def independent (ρ : ProbComp (Ks)) : ProbComp (Msg) := (fun r _ ↦ r) <$> ρ

theorem valid (a : Rows) (ρ : ProbComp (Ks)) : Valid k d a (independent k ρ) := by
  intro f hf
  rw [independent,support_map] at hf
  obtain ⟨r,_,rfl⟩ := hf
  let e : Fin d ⊕ Fin 0 ≃ Fin d := Fintype.equivOfCardEq (by simp)
  exact ⟨0,e,fun b ↦ constant k e b a r⟩

end

/-! ## The stored comparison in terms of vertex messages -/

section
abbrev Assignments := ∀ i, Bits (Nat.choose (aux i) 2)
abbrev Laws := ∀ i, ProbComp (Bits (aux i) → Bits (aux i))
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux

variable (a : Assignments) (μ : Laws)

def Near (F : Readers) := negligible (fun i ↦ ENNReal.ofReal
  |mean i (a i) id (F i) - value i (a i) (μ i) (F i)|)

theorem equivalent {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    (hv : ∀ᶠ i in atTop, Valid i (D i) (a i) (μ i))
    (P : Polynomial ℕ) (F : Readers) (hf : Efficient P F) :
    SignedError.Near F ↔ Near a μ F := by
  obtain ⟨δ,hn,hc⟩ := family _ hl P
  refine ActiveSet.negligible_iff hn ?_
  filter_upwards [hv] with i hi
  rw [self,SignedError.error]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine limit i _ _ _ fun f h ↦ ?_
  obtain ⟨v,e,he⟩ := hi f h
  exact hc i v e _ f he _ (hf i)

theorem full_iff (hr : regular) {D : ℕ → ℕ} (hl : OuterLWE.Secure FreeSet.index D)
    (hv : ∀ᶠ i in atTop, Valid i (D i) (a i) (μ i)) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      Near a μ (fun i ↦ IntervalTriangle.observer i (F i)) := by
  rw [SignedError.full_iff hr]
  exact forall_congr' fun P ↦ forall_congr' fun F ↦ forall_congr' fun hf ↦
    equivalent a μ hl hv (NativeTriangle.budget P) _ (fun i ↦ IntervalTriangle.efficient i P _ (hf i))

theorem independent_iff (hl : regular) (ρ : ∀ i, ProbComp (Bits (aux i))) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      Near a (fun i ↦ independent i (ρ i)) (fun i ↦ IntervalTriangle.observer i (F i)) :=
  full_iff a _ hl hl (Eventually.of_forall fun i ↦ valid i (a i) (ρ i))

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexMessage
