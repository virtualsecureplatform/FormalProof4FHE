import FormalProof4FHE.LWE.GSWOneCircularTangentFairTest

/-! # Two-sample comparison implemented using fair bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
open BoundedUniform Recycle Restriction BinaryGuessCheck Extrapolate
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWQuadraticPreimage

variable {α β : Type} {b t : ℕ}

def pair (P : ProbComp α) (Q : ProbComp β) : ProbComp (α × β) := do
  let x ← P
  let y ← Q
  return (x,y)

theorem pair_bound {P : ProbComp α} {Q : ProbComp β} (hp : CoinBound P b)
    (hq : CoinBound Q t) : CoinBound (pair P Q) (b+t) :=
  coinBound_bind hp fun _ ↦ coinBound_bind (second := 0) hq fun _ ↦ coinBound_pure _ _

theorem pair_law [Fintype α] [SampleableType α] [Fintype β] [SampleableType β]
    {P : ProbComp α} {Q : ProbComp β} (hp : evalDist P = evalDist ($ᵗ α))
    (hq : evalDist Q = evalDist ($ᵗ β)) :
    evalDist (pair P Q) = evalDist ($ᵗ (α × β)) := by
  rw [← FiniteProduct.evalDist_independent_uniform_product, pair, evalDist_bind, hp,
    ← evalDist_bind]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  rw [evalDist_bind, hq, ← evalDist_bind]

def choice (P Q : ProbComp Bool) : ProbComp Bool := do
  let s ← bit
  if s then P else (! ·) <$> Q

theorem choice_bound {P Q : ProbComp Bool} (hp : CoinBound P b) (hq : CoinBound Q b) :
    CoinBound (choice P Q) (1+b) := by
  refine coinBound_bind bit_bound fun s ↦ ?_
  cases s
  · exact coinBound_map _ hq
  exact hp

theorem choice_law {P Q P' Q' : ProbComp Bool}
    (hp : evalDist P = evalDist P') (hq : evalDist Q = evalDist Q') :
    evalDist (choice P Q) = evalDist (signedChoice P' Q') := by
  rw [choice, signedChoice, evalDist_bind, bit_law, ← evalDist_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  cases s
  · exact evalDist_map_eq_of_evalDist_eq hq _
  exact hp

variable (U : ProbComp α) (T : α → ProbComp Bool)

def inner (x y : α) := choice (gate T (pure x >>= T) y) (gate T (U >>= T) y)

def compare (x y : α) := choice (inner U T x y) (U >>= inner U T x)

theorem gate_bound {P : ProbComp α} (hp : CoinBound P b)
    (ht : ∀ x, CoinBound (T x) t) (y : α) :
    CoinBound (gate T (P >>= T) y) ((b+t)+t) := by
  refine coinBound_bind (coinBound_bind hp ht) fun s ↦ ?_
  cases s
  · exact coinBound_pure _ _
  exact ht y

theorem inner_bound (hu : CoinBound U b) (ht : ∀ x, CoinBound (T x) t) (x y : α) :
    CoinBound (inner U T x y) (1+((b+t)+t)) :=
  choice_bound (gate_bound T (coinBound_pure x b) ht y) (gate_bound T hu ht y)

def bits (b t : ℕ) := 1+(b+(1+((b+t)+t)))

theorem compare_bound (hu : CoinBound U b) (ht : ∀ x, CoinBound (T x) t) (x y : α) :
    CoinBound (compare U T x y) (bits b t) :=
  choice_bound ((inner_bound U T hu ht x y).mono (Nat.le_add_left _ _))
    (coinBound_bind hu (inner_bound U T hu ht x))

theorem compare_law {U' : ProbComp α} {T' : α → ProbComp Bool}
    (hu : evalDist U = evalDist U') (ht : ∀ x, evalDist (T x) = evalDist (T' x)) (x y : α) :
    evalDist (compare U T x y) = evalDist (Twin.compare U' T' x y) := by
  have hg (P P' : ProbComp α) (hp : evalDist P = evalDist P') (z : α) :
      evalDist (gate T (P >>= T) z) = evalDist (gate T' (P' >>= T') z) := by
    have hs : evalDist (P >>= T) = evalDist (P' >>= T') := by
      rw [evalDist_bind, hp, ← evalDist_bind]
      exact evalDist_bind_congr' _ ht
    unfold gate
    rw [evalDist_bind, hs, ← evalDist_bind]
    refine evalDist_bind_congr' _ fun s ↦ ?_
    cases s
    · rfl
    exact ht z
  have hi (z : α) : evalDist (inner U T x z) = evalDist (square (pure x) U' T' z) :=
    choice_law (hg _ _ rfl z) (hg _ _ hu z)
  refine choice_law (hi y) ?_
  rw [evalDist_bind, hu, ← evalDist_bind]
  exact evalDist_bind_congr' _ hi

variable (k n : ℕ)
local notation "Raw" => BatchTranscript (ZMod (modulus k)) (dimension k) n

def uniformBatch : ProbComp Raw :=
  pair (ProbComp.sampleIID (dimension k) (ProbComp.sampleIID n (residue k)))
    (ProbComp.sampleIID n (residue k))

def rawBits := dimension k * (n * scale k ^ 2) + n * scale k ^ 2

theorem uniform_bound : CoinBound (uniformBatch k n) (rawBits k n) := by
  have h := iid (coinBound_map (residueEquiv k) (coinBound_drawBits _)) n
  exact pair_bound (iid h (dimension k)) h

theorem uniform_law : evalDist (uniformBatch k n) = evalDist ($ᵗ Raw) := by
  have h := uniform_iid (residue_law k) n
  refine pair_law ?_ h
  refine (uniform_iid h (dimension k)).trans ?_
  let f : (Fin (dimension k) → Fin n → ZMod (modulus k)) → Masks (modulus k) (dimension k) n :=
    fun A ↦ A
  have he := evalDist_map_bijective_uniform_cross _ _ (show Function.Bijective f from
    ⟨fun _ _ h ↦ h, fun A ↦ ⟨A,rfl⟩⟩)
  change evalDist (id <$> ($ᵗ (Fin (dimension k) → Fin n → ZMod (modulus k)))) = _ at he
  rw [id_map] at he
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Fair
