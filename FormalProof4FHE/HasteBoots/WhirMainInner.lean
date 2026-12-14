module
public import FormalProof4FHE.HasteBoots.WhirMainFold
public import FormalProof4FHE.HasteBoots.WhirJointBatch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainInner
open WhirGoldFour (K)
open WhirOodBinding (Root Node Ticket)
open WhirPriorScalars (Request View)
open WhirCandidateLedger (Slot)
open WhirSharedSumcheck (State Shift)
open WhirFoldTransfer (Attempt layout)
open WhirJointQueries (Log)
open WhirClassicalRounds (main13)
open WhirJointBatch (main)
open WhirMainFold (Schedule Chain)
open WhirLiftBatch (Row inner)
open WhirAuxLinear (poly)
open WhirBooleanRows (table)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open NativeNTTRoots (goldilocksTop goldilocksTop_half)
open NativeFields (Goldilocks)
open scoped Classical
noncomputable section

variable {S R : Type} {q g : ℕ}

def generator (bits : ℕ) : K :=
  algebraMap Goldilocks K (WhirDomain.shrink goldilocksTop (32-bits))

theorem half (bits : ℕ) (lo : 0 < bits) (hi : bits ≤ 32) :
    generator bits ^ (2^(bits-1)) = -1 := by
  rw [generator,← map_pow,WhirDomain.shrink_eq,← pow_mul,← Nat.pow_add,
    show 32 - bits + (bits - 1) = 31 by omega,goldilocksTop_half,map_neg,map_one]

theorem domain (i : Fin (2^20)) :
    WhirCosetEvaluation.domain (generator 20) 20 i = main.xs i := by
  change _ = WhirDomain.domain 20 i
  rw [WhirDomain.domain,WhirDomain.points,map_pow]
  rfl

/-- Readers are fixed before the execution. The last round goes
directly to the final polynomial, without a new OOD shift. -/
structure Reader (b : ℕ) where
  r : ℕ
  plan : Fin r → Request
  read : Input → View r → WhirFoldTransfer.Frame (2^b)
  states : Slot → Input → View r → State K
  msg : Input → Fin 3 → K

structure Round (S R : Type) (q b k d : ℕ) extends Reader b where
  dst : Input → View r → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k
  shifts : Slot → Input → View r → Shift

structure Readers (S R : Type) (q : ℕ) where
  first : Round S R q 19 1 17
  second : Round S R q 15 4 13
  third : Round S R q 13 4 9
  last : Reader 12
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3

variable (pr : Digest) (grind : g = 17 ∨ g = 18) (cfg : Readers S R q)

/-- Each queried word has already had its high-degree tail removed.
Use the unextended certificate for its low part. -/
def schedule : Schedule S R q g where
  first :=
    let a := cfg.first
    let cert := main13 (0 : Fin 4)
    ⟨pr,a.r,a.plan,LiftWhirAndGkr.round7AgreementUpper 2,
      by decide,by decide,grind,cert,
      by rcases grind with rfl|rfl <;> decide +kernel,
      WhirOrdinary.all_checked.1 (0 : Fin 4),by decide +kernel,a.read,
      generator 20,half 20 (by decide) (by decide),a.states,a.msg,a.dst,a.pick,a.shifts⟩
  second :=
    let a := cfg.second
    let cert := main13 (1 : Fin 4)
    ⟨pr,a.r,a.plan,LiftWhirAndGkr.round7AgreementUpper 2,
      by decide,by decide,grind,cert,
      by rcases grind with rfl|rfl <;> decide +kernel,
      WhirOrdinary.all_checked.1 (1 : Fin 4),by decide +kernel,a.read,
      generator 19,half 19 (by decide) (by decide),a.states,a.msg,a.dst,a.pick,a.shifts⟩
  third :=
    let a := cfg.third
    let cert := main13 (2 : Fin 4)
    ⟨⟨pr,a.r,a.plan,LiftWhirAndGkr.round7AgreementUpper 4,
      ⟨by decide,by decide,by decide +kernel,cert,WhirOrdinary.all_checked.1 (2 : Fin 4)⟩,
      grind,cert,WhirOrdinary.all_checked.1 (2 : Fin 4),by decide +kernel,a.read,
      generator 17,half 17 (by decide) (by decide),a.states,a.msg⟩,a.dst,a.pick,a.shifts⟩
  last :=
    let a := cfg.last
    let cert := main13 (3 : Fin 4)
    ⟨pr,a.r,a.plan,LiftWhirAndGkr.round7AgreementUpper 6,
      ⟨by decide,by decide,by decide +kernel,cert,WhirOrdinary.all_checked.1 (3 : Fin 4)⟩,
      grind,cert,WhirOrdinary.all_checked.1 (3 : Fin 4),by decide +kernel,a.read,
      generator 15,half 15 (by decide) (by decide),a.states,a.msg⟩
  pick := cfg.pick

structure Batch where
  weights : ℕ → K
  alpha : Fin 2 → K
  row : Row (2^20)
  first : K
  second : K
  tail : Fin 228 → K

variable (v : Batch)

def corrected (i : Fin (2^20)) :=
  v.row.1 i - main.xs i ^ (2^18) * (poly v.tail).eval (main.xs i)
def deep (i : Fin 2) :=
  v.row.2.2 i - v.alpha i ^ (2^18) * (poly v.tail).eval (v.alpha i)

def initial : State K :=
  ⟨2^18,fun _ => 0,fun i => v.weights i +
    (v.first * table (v.alpha 0) 18 i + v.second * table (v.alpha 1) 18 i),
    v.row.2.1 + v.first * deep v 0 + v.second * deep v 1⟩

def root : Root 18 :=
  (schedule pr grind cfg).first.src (fun i j => corrected v (layout 19 1 (i,j)))

def node : Node 18 := ⟨root pr grind cfg v,initial v⟩

theorem flat (i : Fin (2^20)) : (root pr grind cfg v).flat i = corrected v i := by
  change corrected v (layout 19 1 ((layout 19 1).symm i)) = _
  rw [Equiv.apply_symm_apply]

def Inner := inner 18 228 main.cert.A main.xs v.weights v.alpha v.row v.first v.second

theorem recover (ok : (node pr grind cfg v).ok) : Inner v := by
  obtain ⟨j,near,valid⟩ := ok
  let a := WhirOodBinding.row (root pr grind cfg v) j
  let p := WhirOodBinding.polynomial 18 a
  have deg : p.natDegree < 2^18 := WhirOodBinding.degree 18 a
  have rep : WhirOodBinding.represents 18 p a := WhirOodBinding.represents_poly 18 a
  refine ⟨p,poly v.tail,deg,Or.inl ((WhirFoldTransfer.poly_degree (by decide) _).trans_lt
    (by decide)),?_,?_⟩
  · apply le_trans near
    apply Finset.card_le_card
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change WhirCosetEvaluation.value 18 a (WhirCosetEvaluation.domain (generator 20) 20 i) =
      (root pr grind cfg v).flat i at h
    have pt (l : Fin (2^20)) (hit : WhirCosetEvaluation.value 18 a
        (WhirCosetEvaluation.domain (generator 20) 20 l) = (root pr grind cfg v).flat l) :
        p.eval (main.xs l) = corrected v l := by
      rw [domain,WhirOodBinding.value_eq deg rep,flat] at hit
      exact hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,pt i h⟩
  · change WhirSharedSumcheck.dot (2^18) _ _ = _
    change WhirSharedSumcheck.dot (2^18) a (initial v).weight = (initial v).sigma at valid
    refine Eq.trans ?_ valid
    apply Finset.sum_congr rfl
    intro i hi
    rw [rep i (Finset.mem_range.mp hi)]
    rfl

variable (step : S → OracleMachine.Command S R) (start : S)

theorem sound :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^166) +
      ((q+1 : ℕ) : ENNReal) * (7 / 2^131) ∧
    ∀ u ∉ exc, ∀ x : Batch, Chain step start q (schedule pr grind cfg) u (node pr grind cfg x) →
      Inner x := by
  obtain ⟨e,sz,ok⟩ := WhirMainFold.chain step start q (schedule pr grind cfg)
  exact ⟨e,sz.trans (WhirMainFold.chain_numeric q),fun u free x run =>
    recover pr grind cfg x (ok u free _ run)⟩

end
end FormalProof4FHE.HasteBoots.WhirMainInner
