import FormalProof4FHE.LWE.GSWOneCircularCubeBlockSecurity

/-! # Adaptive readers of XORs of local stored predicates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairQueries
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeCube (Tree Degree)
open CubeBlock (Fits Within chosen)
open PairBalance (test)
open ActiveProducts (correction)
open PairMarkers (stored)

/-! ## Degree of a Boolean function on a fixed set of vertices -/

section

variable {n r b : ℕ}

def Uses (S : Finset (Fin n)) {α : Type} (f : Bits n → α) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

theorem increase {d : ℕ} {f : Bits n → Bool} (hf : Degree d f) (h : d ≤ r) : Degree r f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact NativeCube.raise_degree ih

theorem local_degree (S : Finset (Fin n)) {f : Bits n → Bool}
    (hf : Uses S f) : Degree S.card f := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have he : f = fun _ ↦ f (fun _ ↦ false) := funext fun x ↦ hf x _ (by simp)
    rw [he]
    exact .constant _ _
  | @insert i S hi ih =>
    let g (a : Bool) (s : Bits n) := f (Function.update s i a)
    have hg (a : Bool) : Degree S.card (g a) := by
      apply ih
      intro x y hxy
      apply hf
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj'
      · simp
      have h : j ≠ i := fun h ↦ hi (h ▸ hj')
      simp only [Function.update_of_ne h,hxy j hj']
    have he : f = fun s ↦ g false s ^^ (s i && (g false s ^^ g true s)) := by
      funext s
      have hv : g (s i) s = f s := by simp [g]
      cases h : s i
      · rw [h] at hv
        simp [hv]
      rw [h] at hv
      simp [hv]
    rw [he,Finset.card_insert_of_notMem hi]
    exact .add (NativeCube.raise_degree (hg false)) (.mul i (.add (hg false) (hg true)))

end

/-! ## Local information in the raw stored key -/

section

variable {k n u r b : ℕ}
local notation "I" => Fin (dimension k)
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin n
variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

/-- Agreement on masks, residuals, all pairs meeting the exterior
and all pairs internal to S. -/
def Same (S : Finset V) (X Y : Obs) :=
  (stored k).free X = (stored k).free Y ∧
  ∀ i j : I, (∀ a b, e (.inl a) = i → e (.inl b) = j → a ∈ S ∧ b ∈ S) →
    (stored k).pair X (i,j) = (stored k).pair Y (i,j)

def Reads (S : Finset V) {α : Type} (f : Obs → α) :=
  ∀ X Y, Same e S X Y → f X = f Y

noncomputable def adjust (X : Obs) (x : free) : Obs :=
  X + (0,correction k (chosen e x))

theorem same (S : Finset V) (X : Obs) (x y : free) (hxy : ∀ i ∈ S, x i = y i) :
    Same e S (adjust e X x) (adjust e X y) := by
  constructor
  · simp only [PairMarkers.stored,adjust,Prod.fst_add,Prod.snd_add,PairMarkers.identical]
  intro i j h
  change (X.2 + correction k (chosen e x)) (PairMarkers.first k i j) =
    (X.2 + correction k (chosen e y)) (PairMarkers.first k i j)
  rw [Pi.add_apply,Pi.add_apply,PairMarkers.reference,PairMarkers.reference]
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  cases u with
  | inr a => simp [PairPacking.Meets,CubeBlock.exterior]
  | inl a =>
    cases v with
    | inr b => simp [PairPacking.Meets,CubeBlock.exterior]
    | inl b =>
      obtain ⟨ha,hb⟩ := h a b rfl rfl
      simp only [PairPacking.Meets,CubeBlock.selected,hxy a ha,hxy b hb]

theorem degree {S : Finset V} {f : Obs → Bool} (hf : Reads e S f) (hs : S.card ≤ r)
    (X : Obs) : Degree r (fun x ↦ f (adjust e X x)) :=
  increase (local_degree S (fun x y h ↦ hf _ _ (same e S X x y h))) hs

end

/-! ## Arbitrary parities of local predicates -/

section

variable {k n u r b : ℕ}
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin n
local notation "R" => ZMod (modulus k)
variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

/-- A single parity may involve arbitrarily many local predicates. -/
def Question (r : ℕ) (p : Obs → Bool) :=
  ∃ (J : Type) (L : Finset J) (f : J → Obs → Bool),
    (∀ j, ∃ S : Finset V, S.card ≤ r ∧ Reads e S (f j)) ∧
    ∀ X, p X = decide ((∏ j ∈ L, Parity.bitSign (f j X)) = -1)

theorem question_degree {p : Obs → Bool} (hp : Question e r p) (X : Obs) :
    Degree r (fun x ↦ p (adjust e X x)) := by
  obtain ⟨J,L,f,hf,he⟩ := hp
  simp_rw [he]
  refine NativeCube.degree_sum L (g := fun j x ↦ f j (adjust e X x)) fun j ↦ ?_
  obtain ⟨S,hs,hh⟩ := hf j
  exact degree e hh hs X

noncomputable def pair (p : V × V) (X : Obs) :=
  (stored k).pair X (e (.inl p.1),e (.inl p.2))

theorem pair_local (p : V × V) {α : Type} (f : Obs → R → α) :
    Reads e {p.1,p.2} (fun X ↦ f ((stored k).free X) (pair e p X)) := by
  intro X Y h
  have he : pair e p X = pair e p Y := h.2 _ _ (by
    intro a b ha hb
    obtain rfl := Sum.inl.inj (e.injective ha)
    obtain rfl := Sum.inl.inj (e.injective hb)
    simp)
  simp only [he,h.1]

theorem all_pairs (L : Finset (V × V)) (f : V × V → Obs → R → Bool) :
    Question e 2 (fun X ↦ decide
      ((∏ p ∈ L, Parity.bitSign (f p ((stored k).free X) (pair e p X))) = -1)) := by
  refine ⟨_,L,fun p X ↦ f p ((stored k).free X) (pair e p X),
    fun p ↦ ⟨_,?_,pair_local e p (f p)⟩,fun _ ↦ rfl⟩
  exact (Finset.card_insert_le _ _).trans (by simp)

end

/-! ## Adaptive questions with free branching and private randomness -/

section

variable {k n u r b : ℕ}
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k

variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

inductive Reader (r : ℕ) : ℕ → (Obs → ℝ) → Prop
  | leaf (b : ℕ) (a : ℝ) (ha : |a| ≤ 1) : Reader r b (fun _ ↦ a)
  | choose {b : ℕ} {J : Type} (g : Obs → J) (hg : Reads e ∅ g)
      (f : J → Obs → ℝ) (hf : ∀ j, Reader r b (f j)) :
      Reader r b (fun X ↦ f (g X) X)
  | random {b : ℕ} {J : Type} [Fintype J] (μ : ProbComp J)
      (f : J → Obs → ℝ) (hf : ∀ j, Reader r b (f j)) :
      Reader r b (fun X ↦ expectation μ (fun j ↦ f j X))
  | ask {b : ℕ} {p : Obs → Bool} (hp : Question e r p) {f g : Obs → ℝ}
      (hf : Reader r b f) (hg : Reader r b g) :
      Reader r (b+1) (fun X ↦ if p X then f X else g X)

theorem tree {f : Obs → ℝ} (hf : Reader e r b f) (X : Obs) :
    Tree r b (fun x ↦ f (adjust e X x)) := by
  induction hf with
  | leaf b a ha => exact .leaf b a ha
  | choose g hg f _ ih =>
    have he (x : free) : g (adjust e X x) = g (adjust e X (fun _ ↦ false)) :=
      hg _ _ (same e ∅ X _ _ (by simp))
    simp only [he]
    exact ih _
  | random μ f _ ih => exact .random μ (fun j x ↦ f j (adjust e X x)) ih
  | ask hp _ _ ih ig => exact .query (question_degree e hp X) ih ig

theorem within {F : offer} (hr : Fits k n r b 0) (hf : Reader e r b (test k F)) :
    Within F :=
  CubeBlock.within e hr (fun X ↦ tree e hf X)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairQueries
