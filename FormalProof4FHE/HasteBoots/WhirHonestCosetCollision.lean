module
public import FormalProof4FHE.HasteBoots.WhirHonestCosetLaw
public import FormalProof4FHE.HasteBoots.WhirCounting

@[expose] public section
/-! Distinct degree-bounded polynomials selected before a WHIR query
agree on at most floor((k - 1) / lanes) complete cosets. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCosetCollision
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (State collectState)
open WhirSequentialQueries (Steps)
open WhirHonestCosetLaw (Result prefixProgram agreement)
open WhirGroundQueries (answer)
open WhirJointQueries (Seed positions whole whole_count unique_iff)
open WhirLifetimeSearch (path)
open WhirLogSelection (Trace)
open Polynomial MeasureTheory
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {N lanes bits : ℕ}

structure Pair (F : Type) [Field F] (N k : ℕ) where
  xs : Fin N → F
  distinct : Function.Injective xs
  left : F[X]
  right : F[X]
  ne : left ≠ right
  dl : left.natDegree < k
  dr : right.natDegree < k

variable {k : ℕ} (layout : Fin (2^bits) × Fin lanes ≃ Fin N)

def matching (v : Pair F N k) :=
  Finset.univ.filter fun j => v.left.eval (v.xs j) = v.right.eval (v.xs j)

def allowed (v : Pair F N k) := whole lanes layout (matching v)

theorem size (pos : 0 < lanes) (v : Pair F N k) :
    (allowed layout v).card ≤ (k-1)/lanes := by
  have bound := WhirCounting.intersection v.xs (fun i => v.right.eval (v.xs i))
    v.distinct v.ne v.dl v.dr (matching v) (matching v)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ _ => rfl)
  rw [Finset.inter_self] at bound
  exact (Nat.le_div_iff_mul_le pos).mpr ((whole_count layout (matching v)).trans bound)

private theorem subset (z : World → Result) (keep : Result → Prop) (v : World → Pair F N k)
    (t : ℕ) :
    {w | keep (z w) ∧ ∀ j ∈
      (positions (z w).2.1 ((z w).2.2.getD 0) bits t w).mergeSort.dedup,
      j ∈ (allowed layout (v w)).image Fin.val} ⊆
    {w | keep (z w) ∧ ∀ i, WhirGroundLaw.draws bits t (z w).2.1 ((z w).2.2.getD 0) w i ∈
      allowed layout (v w)} := by
  rintro w ⟨retain,h⟩
  refine ⟨retain,?_⟩
  rw [unique_iff,WhirGroundLaw.ordered] at h
  intro i
  have m := h _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
  exact Fin.ext eq ▸ hj

private theorem applyBound (p : OracleProgram.Program Result) (t : ℕ) (pos : 0 < lanes)
    (keep : Result → Prop) (pick : Trace → Result → Pair F N k)
    (bound : ∀ (good : Trace → Result → Finset (Fin (2^bits))) (rate : ENNReal),
      (∀ w, keep (answer p w) → WhirPartialQueries.fraction bits
        (good (path p w) (answer p w)) ≤ rate) →
      law {w | keep (answer p w) ∧ ∀ i, WhirGroundLaw.draws bits t (answer p w).2.1
        ((answer p w).2.2.getD 0) w i ∈ good (path p w) (answer p w)} ≤
        law {w | keep (answer p w)} * rate^t) :
    let z := answer p
    law {w | keep (z w) ∧ ∀ j ∈
      (positions (z w).2.1 ((z w).2.2.getD 0) bits t w).mergeSort.dedup,
      j ∈ (allowed layout (pick (path p w) (z w))).image Fin.val} ≤
      law {w | keep (z w)} * ((((k-1)/lanes : ℕ) : ENNReal) / 2^bits)^t := by
  intro z
  refine (measure_mono (subset layout z keep (fun w => pick (path p w) (z w)) t)).trans
    (bound (fun l a => allowed layout (pick l a)) _ ?_)
  intro w _
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (size layout pos _)) _

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

variable (steps : State → Steps) (protocol : State → Input) (profile : State → Digest)
    (difficulty fuel : State × Transcript → Seed → ℕ)

attribute [local irreducible] prefixProgram

theorem collision (t : ℕ) (fits : bits ≤ 64) (pos : 0 < lanes)
    (keep : Result → Prop) (pick : Trace → Result → Pair F N k) :
    let p := prefixProgram u recipes space aux l fields steps protocol profile difficulty fuel
    let z := answer p
    law {w | keep (z w) ∧ ∀ j ∈
      (positions (z w).2.1 ((z w).2.2.getD 0) bits t w).mergeSort.dedup,
      j ∈ (allowed layout (pick (path p w) (z w))).image Fin.val} ≤
      law {w | keep (z w)} * ((((k-1)/lanes : ℕ) : ENNReal) / 2^bits)^t := by
  intro p
  exact applyBound layout p t pos keep pick
    (agreement u recipes space aux l fields steps protocol profile difficulty fuel bits t fits keep)

end
end FormalProof4FHE.HasteBoots.WhirHonestCosetCollision
