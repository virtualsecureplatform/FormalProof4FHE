import FormalProof4FHE.LWE.GSWOneCircularReorderWiring

/-! # Boolean circuits with fan-in two and arbitrary wiring

Signals are Boolean functions on a common input domain. A gate uses only
its two input bits. Series composition permits sharing, parallel composition
adds sizes, and outputs may select any of the available signals. -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

abbrev Signals (X : Type) := Set (X → Bool)

inductive Builds {X : Type} : Signals X → Signals X → ℕ → Prop
  | wires {S T} (h : T ⊆ S) : Builds S T 0
  | constant (S) (b : Bool) : Builds S {fun _ ↦ b} 0
  | gate {S} {a b : X → Bool} (ha : a ∈ S) (hb : b ∈ S) (g : Bool → Bool → Bool) :
      Builds S {fun x ↦ g (a x) (b x)} 1
  | parallel {S T U m n} : Builds S T m → Builds S U n → Builds S (T ∪ U) (m+n)
  | series {S T U m n} : Builds S T m → Builds T U n → Builds S U (m+n)
  | budget {S T m n} : Builds S T m → m ≤ n → Builds S T n

variable {X Y : Type} {S T : Signals X} {m n : ℕ}

def pull (f : Y → X) (A : Signals X) : Signals Y := (fun g ↦ g ∘ f) '' A

theorem Builds.subst (h : Builds S T m) (f : Y → X) :
    Builds (pull f S) (pull f T) m := by
  induction h with
  | wires h => exact .wires (Set.image_mono h)
  | constant S b =>
    simp only [pull,Set.image_singleton]
    exact .constant _ _
  | gate ha hb g =>
    simp only [pull,Set.image_singleton]
    exact .gate (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb) g
  | parallel _ _ h k =>
    simp only [pull,Set.image_union]
    exact .parallel h k
  | series _ _ h k => exact .series h k
  | budget _ h ih => exact .budget ih h

theorem single {a : X → Bool} (h : a ∈ S) : Builds S {a} 0 :=
  .wires (Set.singleton_subset_iff.mpr h)

theorem combine {a b : X → Bool} (ha : Builds S {a} m) (hb : Builds S {b} n)
    (g : Bool → Bool → Bool) : Builds S {fun x ↦ g (a x) (b x)} (m+n+1) :=
  .series (.parallel ha hb) (.gate (Or.inl rfl) (Or.inr rfl) g)

theorem bank {I : Type} [Fintype I] (a : I → X → Bool)
    (h : ∀ i, Builds S {a i} m) : Builds S (Set.range a) (Fintype.card I * m) := by
  classical
  suffices ∀ t : Finset I, Builds S (a '' (t : Set I)) (t.card * m) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.image_empty, Finset.card_empty,zero_mul]
    exact .wires (Set.empty_subset _)
  | @insert i t hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Finset.card_insert_of_notMem hi,
      Nat.succ_mul,add_comm]
    exact .parallel (h i) ih

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
