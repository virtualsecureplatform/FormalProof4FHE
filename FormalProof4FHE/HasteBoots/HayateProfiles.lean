module
public import FormalProof4FHE.HasteBoots.HayateQuantumFold

@[expose] public section
/-!
# Joint quantum fold and query bound for both PQ128 openings

All four main and three switching rounds use the same oracle table
and adversary. One answer has 576 eight-byte words. Each round uses
its actual prefix length. The event includes exhaustion on any scalar
challenge and a false pullback with matching decoded prefixes. Other
parts of the verifier are outside this event.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfiles

open NativeFields Protocol16VirtualAndQromSecurity LiftWhirAndGkr WhirClassicalRounds
open HayateRounds HayateFold HayateQuantumFold HayateReplay HayateFiatShamir
open WhirNoPowQueries Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

/-- The two-adic generator and squaring schedule of the native field. -/
def generator (bits : ℕ) : Goldilocks := 1753635133440165772 ^ (2^(32-bits) : ℕ)

theorem half {bits : ℕ} (pos : 0 < bits) (width : bits ≤ 32) :
    generator bits ^ (2^(bits-1) : ℕ) = -1 := by
  rw [generator, ← pow_mul, ← pow_add, show 32-bits+(bits-1) = 31 by omega]
  exact goldilocks_top_arithmetic

def root (bits : ℕ) := algebraMap Goldilocks HayateGoldSix.K (generator bits)

theorem half_root {bits : ℕ} (pos : 0 < bits) (width : bits ≤ 21) :
    root bits ^ (2^(bits-1) : ℕ) = -1 := by
  rw [root, ← map_pow, half pos (by omega), map_neg, map_one]

variable (prof : Protocol16BlowupProfile) (role : Bool)

abbrev rounds := (schedule prof true role).numRounds

theorem shape : rounds prof role = (if role then 4 else 3) ∧
    ∀ i : Fin (rounds prof role), let t := draws (schedule prof true role) i
      80 ≤ t ∧ t ≤ 576 := by
  cases prof <;> cases role <;> decide +kernel

theorem draws_bound (i : Fin (rounds prof role)) :
    HayateQuery.budget (schedule prof true role) i ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ) := by
  cases role
  · exact (HayateQuery.powers prof).2.1 i
  · exact (HayateQuery.powers prof).1 i

abbrev Tape := RawNoPow 576

structure View (D : Type) (Leaf : Type 1) (b k : ℕ) where
  X : Type
  S : Type
  replay : Machine X Tape S (k+1)
  decode : Decoder X b k
  tag : Fin (k+1) × X → D
  inj : Function.Injective tag
  init : (D → Tape) → Leaf → S
  stable : ∀ g j, (∀ z, z ∉ Set.range tag → g z = j z) → init g = init j

abbrev Opening (D : Type) (Leaf : Type 1) := (i : Fin (rounds prof role)) →
  View D Leaf (indexBits (schedule prof true role) i) (factor (schedule prof true role) i)

variable {D : Type} {L : LocalSig} {W : QReg → Type} {A : QReg}
    [Fintype D] [DecidableEq D] (I : L.Interp)
    (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

abbrev Leaf (W : QReg → Type) := Σ B, W B

def event (v : Opening prof role D (Leaf W)) (i : Fin (rounds prof role)) :=
  let s := schedule prof true role
  let w := root (indexBits s i + factor s i)
  failed (W := W) (params prof true role i) w (v i).decode ((shape prof role).2 i).2
    (v i).replay (v i).tag (v i).init

theorem one_round (v : Opening prof role D (Leaf W)) (i : Fin (rounds prof role))
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) :
    success I adv ρ (event prof role v i) ≤ ENNReal.ofReal (1 / (2:ℝ)^136) := by
  let p := params prof true role i
  have hs := (sizes prof true role i).2.2
  have cap := draws_bound prof role i
  exact (quantum p _ (v i).decode ((shape prof role).2 i).2 (v i).replay
    I adv ρ (v i).tag (v i).init (half_root p.pos p.width) (by decide) hs.2
    (cap.trans_lt (by norm_num)) (v i).inj (v i).stable hq hQ).trans
    (scaled qt qt' 136 (small p.width hs.1 cap))

def anyRound (v : Opening prof role D (Leaf W)) (oracle : D → Tape) (leaf : Leaf W) :=
  ∃ i, event prof role v i oracle leaf

theorem opening (v : Opening prof role D (Leaf W))
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) :
    success I adv ρ (anyRound prof role v) ≤
      ENNReal.ofReal ((if role then 4 else 3 : ℝ) * (1 / (2:ℝ)^136)) := by
  refine (covered I adv ρ _ (event prof role v) (fun _ _ h => h)).trans
    ((Finset.sum_le_sum (fun i _ => one_round prof role I adv ρ v i hq hQ qt qt')).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, (shape prof role).1, nsmul_eq_mul]
  cases role <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [ENNReal.ofReal_mul (by positivity)] <;> norm_num

/-- Union over the seven positions in both schedules. No independence
    is required between the seven events. -/
theorem both (main : Opening prof true D (Leaf W)) (key : Opening prof false D (Leaf W))
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) :
    success I adv ρ (fun g x => anyRound prof true main g x ∨ anyRound prof false key g x)
      ≤ ENNReal.ofReal (1 / (2:ℝ)^133) := by
  refine (split_success I adv ρ _ (anyRound prof true main) (anyRound prof false key)
    (fun _ _ h => h)).trans ((add_le_add (opening prof true I adv ρ main hq hQ qt qt')
      (opening prof false I adv ρ key hq hQ qt qt')).trans ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateProfiles
