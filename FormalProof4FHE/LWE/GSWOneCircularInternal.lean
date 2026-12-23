import FormalProof4FHE.LWE.GSWOneCircularSidesMass

/-! # Randomizing only products internal to selected blocks -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Internal
open Interaction Extrapolate Sides

variable {q d b m : ℕ} [NeZero q]

structure Blocks (d b m : ℕ) where
  part : Fin b → Groups d
  size : ∀ i, m ≤ (part i).card

local notation "Rows" => Groups (d.choose 2)

variable (P Q : Blocks d b m)

def withinBlock (B : Groups d) (c : Triangle.Index d) : Prop :=
  (Half.pair c).1 ∈ B ∧ (Half.pair c).2 ∈ B

instance (B : Groups d) (c : Triangle.Index d) : Decidable (withinBlock B c) := by
  unfold withinBlock
  infer_instance

def touches (A : Rows) :=
  Finset.univ.filter fun i ↦ ∃ c ∈ A, withinBlock (P.part i) c

def retain (S T : Groups b) : Rows :=
  Finset.univ.filter fun c ↦
    (∀ i ∈ S, ¬withinBlock (P.part i) c) ∧ (∀ i ∈ T, ¬withinBlock (Q.part i) c)

theorem separate (A : Rows) (S T : Groups b) :
    monomialAt A (retain P Q S T) =
      avoid (touches P A) S * avoid (touches Q A) T := by
  have he : A ⊆ retain P Q S T ↔ touches P A ⊆ Sᶜ ∧ touches Q A ⊆ Tᶜ := by
    simp only [Finset.subset_iff, retain, touches, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_compl]
    constructor
    · intro h
      constructor
      · rintro i ⟨c,hc,hi⟩ hs
        exact (h hc).1 i hs hi
      · rintro i ⟨c,hc,hi⟩ ht
        exact (h hc).2 i ht hi
    · rintro ⟨hs,ht⟩ c hc
      exact ⟨fun _ hi h ↦ hs ⟨c,hc,h⟩ hi, fun _ hi h ↦ ht ⟨c,hc,h⟩ hi⟩
  simp only [avoid, monomialAt, he]
  split_ifs <;> simp_all

variable (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)
local notation "Input" => BatchTranscript (ZMod q) m (d.choose 2)

def orient (B : Groups d) : Oriented.Plan d :=
  fun c ↦ decide ((Half.pair c).1 ∉ B)

theorem known (B : Groups d) (c : Triangle.Index d) (h : ¬withinBlock B c) :
    Oriented.owner (orient B) c ∉ B := by
  by_cases he : (Half.pair c).1 ∈ B
  · simpa [Oriented.owner, orient, he] using (fun h' ↦ h ⟨he,h'⟩ : (Half.pair c).2 ∉ B)
  simp [Oriented.owner, orient, he]

def test (S T : Groups b) : Input → ProbComp Bool :=
  if hs : S.Nonempty then
    padded a K (orient (P.part (S.min' hs))) (retain P Q S T) (P.size (S.min' hs))
  else if ht : T.Nonempty then
    padded a K (orient (Q.part (T.min' ht))) (retain P Q S T) (Q.size (T.min' ht))
  else fun _ ↦ pure false

noncomputable def profile (S T : Groups b) := Color.value a χ K (retain P Q S T)

theorem test_delta (S T : Groups b) (h : S.Nonempty ∨ T.Nonempty) :
    delta X Y (test P Q a K S T) = profile P Q a χ K S T := by
  unfold test profile
  split
  · rename_i hs
    apply padded_delta
    exact fun c hc ↦ known _ c ((Finset.mem_filter.mp hc).2.1 _ (S.min'_mem hs))
  · rename_i hs
    rw [dite_eq_left (h.resolve_left hs)]
    apply padded_delta
    exact fun c hc ↦ known _ c ((Finset.mem_filter.mp hc).2.2 _ (T.min'_mem _))

end FormalProof4FHE.LWE.GSWOneCircular.Internal
