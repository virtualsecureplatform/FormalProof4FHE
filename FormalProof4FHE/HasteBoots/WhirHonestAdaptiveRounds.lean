module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveTrial
public import FormalProof4FHE.HasteBoots.WhirHonestTrialFrame

@[expose] public section
/-! The collector can choose the public data and proof preparation on the same tape.
The residual events record the exceptions to the reconstruction proof. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRounds
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirRepresentative (Geometry step final Reached)
open WhirCausalTrace (prog Ready)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output)
open WhirContinuation (Trace)
open WhirTrialCoverage (aux read0 read1 read2 read3 a0 a1 a2 a3)
open WhirCausalQueries (Within Tested Enough sumPrice nonneg)
open WhirFoldTransfer (valid)
open WhirHonestAdaptiveTrial (threshold)
noncomputable section

structure Plan (n m k g : ℕ) where
  pr : Digest
  pub : Public n m k
  z : Geometry g
  q : ℕ
  fuel : ℕ
  init : Check (Parent × Wire k)

variable {n m k g : ℕ} [NeZero k] (r : Plan n m k g)

abbrev start := prog r.pr r.pub r.z r.q r.fuel r.init
abbrev cfg := aux r.pr r.pub r.z r.q
abbrev capped := Within r.pr r.pub r.z r.q r.fuel r.init
abbrev reached := Reached r.z r.pr r.pub r.q r.fuel r.init

def residual : Set World := {u | ¬ Ready r.pr r.pub r.z r.q r.fuel r.init u} ∪
  WhirSeedPrefix.bad (step k) (start r) r.q 32

def samples (u : World) (a : Parent) (p : Wire k) (o : Output k) (tr : Trace) :=
  let c := final r.z r.pr r.pub r.q r.fuel r.init u
  Tested (cfg r).first.toConfig (a0 r.pr r.pub r.z r.q c a p o tr) u ∧
  Tested (cfg r).second.toConfig (a1 r.pr r.pub r.z r.q c p tr) u ∧
  Tested (cfg r).third.toConfig (a2 r.pr r.pub r.z r.q c p tr) u ∧
  let last := a3 r.pr r.pub u c p tr
  valid (cfg r).last.w 6 34 g last u ∧ Enough (cfg r).last last

def sound (u : World) := ∀ a p o tr, reached r u a p o tr → samples r u a p o tr

def price (limit g : ℕ) := (limit : ENNReal) * ENNReal.ofReal (sumPrice g : ℝ)

variable {X : Type} (pre : OracleProgram.Program X) (choose : X → Plan n m k g)

set_option maxHeartbeats 1600000 in
theorem machine (sep : Separated pre) (limit : ℕ) :
    ∃ exc : Set World, law exc ≤ price limit g ∧
      ∀ u ∉ exc, let v := choose (answer pre u)
        u ∉ residual v → capped v limit u →
        sound v u := by
  let trial := fun x => start (choose x)
  let budget := fun x => (choose x).q
  obtain ⟨e0,b0,h0⟩ := threshold (b := 15) (k := 2) pre (fun _ => step k) trial budget
    (fun x => let v := choose x; read0 v.pr v.pub v.z v.q v.fuel v.init)
    (fun x => (cfg (choose x)).first.w) 13 106 g 62259 sep limit (by decide)
  obtain ⟨e1,b1,h1⟩ := threshold (b := 13) (k := 3) pre (fun _ => step k) trial budget
    (fun x => let v := choose x; read1 v.pr v.pub v.z v.q v.fuel v.init)
    (fun x => (cfg (choose x)).second.w) 10 78 g 21626 sep limit (by decide)
  obtain ⟨e2,b2,h2⟩ := threshold (b := 12) (k := 3) pre (fun _ => step k) trial budget
    (fun x => let v := choose x; read2 v.pr v.pub v.z v.q v.fuel v.init)
    (fun x => (cfg (choose x)).third.w) 7 47 g 5570 sep limit (by decide)
  obtain ⟨e3,b3,h3⟩ := threshold (b := 13) (k := 1) pre (fun _ => step k) trial budget
    (fun x => let v := choose x; read3 v.pr v.pub v.z v.q v.fuel v.init)
    (fun x => (cfg (choose x)).last.w) 6 34 g 1489 sep limit (by decide)
  change law e0 ≤ (limit : ENNReal) * ENNReal.ofReal
    (WhirCausalQueries.price g 15 2 106 62259 : ℝ) at b0
  change law e1 ≤ (limit : ENNReal) * ENNReal.ofReal
    (WhirCausalQueries.price g 13 3 78 21626 : ℝ) at b1
  change law e2 ≤ (limit : ENNReal) * ENNReal.ofReal
    (WhirCausalQueries.price g 12 3 47 5570 : ℝ) at b2
  change law e3 ≤ (limit : ENNReal) * ENNReal.ofReal
    (WhirCausalQueries.price g 13 1 34 1489 : ℝ) at b3
  refine ⟨WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),
    (measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add b0 b1))
      ((measure_union_le _ _).trans (add_le_add b2 b3))).trans ?_)
    unfold price
    rw [← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have combine (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (y : ℝ) = ENNReal.ofReal ((x+y : ℚ) : ℝ) := by
      rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hy)]
    rw [combine _ _ (nonneg ..) (nonneg ..),combine _ _ (nonneg ..) (nonneg ..),
      combine _ _ (add_nonneg (nonneg ..) (nonneg ..)) (add_nonneg (nonneg ..) (nonneg ..))]
    exact le_rfl
  intro u outside v clean small a p o tr hit
  simp only [Set.mem_union,not_or] at outside
  obtain ⟨good,⟨n0,n1⟩,n2,n3⟩ := outside
  simp only [residual,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at clean
  obtain ⟨c0,c1,c2,c3,ok⟩ := WhirTrialCoverage.machine v.pr v.pub v.z v.q v.fuel v.init
    hit clean.1 good clean.2
  obtain ⟨f0,f1,f2,f3⟩ := WhirHonestTrialFrame.machine v.pr v.pub v.z v.q v.fuel v.init hit
  exact ⟨h0 u n0 (small 106 (by simp)) _ c0 f0,
    h1 u n1 (small 78 (by simp)) _ c1 f1,
    h2 u n2 (small 47 (by simp)) _ c2 f2,ok,h3 u n3 (small 34 (by simp)) _ c3 f3 ok⟩

def failure (limit : ℕ) : Set World := {u |
  let v := choose (answer pre u)
  capped v limit u ∧ ¬ sound v u}

private theorem combine {V : Type} (choose : World → V) (bad : V → Set World)
    (cap pass : V → World → Prop) (amount : ENNReal)
    (guarded : ∃ exc : Set World, law exc ≤ amount ∧
      ∀ u ∉ exc, let v := choose u
        u ∉ bad v → cap v u → pass v u) :
    law {u | let v := choose u; cap v u ∧ ¬ pass v u} ≤
      amount + law {u | u ∈ bad (choose u)} := by
  obtain ⟨e,se,ok⟩ := guarded
  refine (measure_mono ?_).trans ((measure_union_le e _).trans (add_le_add se le_rfl))
  rintro u ⟨small,no⟩
  exact or_iff_not_imp_left.mpr fun out => by_contra fun clean =>
    no (ok u out clean small)

theorem risk (sep : Separated pre) (limit : ℕ) :
    law (failure pre choose limit) ≤ price limit g +
      law {u | u ∈ residual (choose (answer pre u))} :=
  combine (fun u => choose (answer pre u)) residual (fun v => capped v limit) sound
    (price limit g) (machine pre choose sep limit)

theorem fixed_residual (hq : r.q ≤ 2^46) :
    law (residual r) ≤ 1 / 2^369 + 1 / 2^163 := by
  exact (measure_union_le _ _).trans (add_le_add
    (WhirCausalTrace.ready r.pr r.pub r.z r.q r.fuel r.init hq)
    ((WhirSeedPrefix.bound (step k) (start r) r.q 32 le_rfl).trans
      (WhirSeedPrefix.full32 r.q hq)))

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRounds
