module
public import FormalProof4FHE.HasteBoots.WhirHonestStableEstimate

@[expose] public section
/-! Validate gate reads against the allocated PBS interval once per registry entry. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStableTable
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestQueryBounds (failure)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirGoldFour (K)
open WhirHonestPostRisk (profiles)
open WhirHonestGateTable (Table design fixedWires dynamicWires staticTest dynamicTest)
open WhirHonestGateInputs (build check)
open WhirHonestGateLayout (gates compiled)
open WhirHonestGateCapacity (gateLimit gateBound)
open WhirPbsHonest (Wiring)
open WhirPbsPlacement (gateEnd)
open WhirHonestCompletionTable (initial total Reliable)
open WhirHonestCompletionScore (fits)
open WhirHonestCompletionTradeoff (preCost)
open WhirHonestCompletionLimit (formula)
open WhirHonestSelectedTable (maximum selected)
noncomputable section

open WhirGateLayout (Circuit)
open WhirOtp (Memory)
open WhirPbsWord (memory)

example (a : Memory) (t : Circuit 1 2 2) :
    let gate : WhirOtp.Terms := [(8,1)]
    let c : Circuit 1 2 2 := { t with
      equations := fun _ => ⟨-WhirOtp.eval (memory t a) gate,[],gate⟩
      aux := by simp [WhirStageWeights.Fits]
      gate := by simp [WhirStageWeights.Fits,gate] }
    (c.equations 0).gate ≠ [] ∧ WhirHonestStableRows.check a c 1 [1] = true ∧
      WhirHonestStableRows.check a c 1 [2] = false := by
  intro gate c
  refine ⟨List.cons_ne_nil _ _,?_,?_⟩
  · apply WhirHonestStableRows.relax
    apply decide_eq_true
    intro i
    constructor
    · change ∀ e ∈ gate, 1 ≤ e.1 / 4 ∧ e.1 / 4 ∉ [1]
      simp [gate]
    · change -WhirOtp.eval (memory t a) gate + WhirOtp.eval a [] +
        WhirOtp.eval (memory t a) gate = 0
      rw [show WhirOtp.eval a [] = 0 from rfl,add_zero,neg_add_cancel]
  · apply decide_eq_false
    intro h
    exact (h 0).2.1 (8,1) (by change (8,1) ∈ gate; simp [gate]) (by decide)

theorem preserves {n m k : ℕ} (a : Memory) (t : Circuit n m k) (s len : ℕ)
    (old : WhirHonestStableRows.strict a t (s + len) [] = true) :
    WhirHonestStableRows.reserved a t s len = true := by
  apply decide_eq_true
  intro i
  obtain ⟨guard,zero⟩ := of_decide_eq_true old i
  refine ⟨?_,fun e he => .inr (guard e he).1,zero⟩
  intro e he
  exact .inl ((Nat.le_add_right s len).trans (guard e he).1)

theorem gain (a : Memory) (t : Circuit 1 2 2) :
    let gate : WhirOtp.Terms := [(0,1),(0,-1)]
    let c : Circuit 1 2 2 := { t with
      equations := fun _ => ⟨0,[],gate⟩
      aux := by simp [WhirStageWeights.Fits]
      gate := by simp [WhirStageWeights.Fits,gate] }
    WhirHonestStableRows.strict a c 2 [] = false ∧
    WhirHonestStableRows.reserved a c 1 1 = true ∧
    WhirHonestStableRows.check a c 1 [0] = false := by
  intro gate c
  have first : (0,1) ∈ (c.equations 0).gate := List.mem_cons_self
  refine ⟨decide_eq_false (fun h => ?_),decide_eq_true ?_,decide_eq_false (fun h => ?_)⟩
  · exact (by decide : ¬ 2 ≤ 0 / 4) ((h 0).1 _ first).1
  · intro i
    refine ⟨WhirHonestGateSupport.cancellation _ _ 1,?_,?_⟩
    · change ∀ e ∈ gate, e.1 / 4 < 1 ∨ 1 + 1 ≤ e.1 / 4
      simp [gate]
    · change 0 + WhirOtp.eval a [] + WhirOtp.eval (memory c a) gate = 0
      simp [WhirOtp.eval,gate]
  · exact (h 0).2.1 _ first (by decide)

theorem raised {n m k : ℕ} (a : WhirOtp.Memory) (t : WhirGateLayout.Circuit n m k)
    (s count len : ℕ) (h : len ≤ count)
    (ok : WhirHonestStableRows.reserved a t s count = true) :
    WhirHonestStableRows.check a t s (List.range' s len) = true := by
  rw [← WhirHonestStableRows.interval]
  exact WhirHonestStableRows.shorter a t s h ok

variable {ι : Type} [Fintype ι] (t : Table ι) (l : Layout)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (count : ι → ℕ)

def rows := decide (∀ j,
  let job := (t.seed j).base.job
  WhirHonestStableRows.reserved t.aux job.layout.plan.template (gateEnd job) (count j) = true)

def test := decide (0 < t.c.attempts ∧ WhirHonestCheckedRoutes.test t.c = true ∧
  rows t count = true ∧ (g = 17 ∨ g = 18) ∧ (l.width 0).val = 1 ∧ (l.width 3).val = 1 ∧
  fits t.c.fuel (initial t l) (maximum t) (preCost t l) (total t l g) (profiles aux).card = true)

theorem previous (ok : WhirHonestSelectedTable.test t l aux = true) :
    test t l aux count = true := by
  simp only [WhirHonestSelectedTable.test,decide_eq_true_eq] at ok
  obtain ⟨_,tries,checked,seed,grind,w0,w3,pass⟩ := ok
  refine decide_eq_true ⟨tries,checked,?_,grind,w0,w3,pass⟩
  unfold rows
  apply decide_eq_true
  intro j
  dsimp only
  rw [WhirHonestStableRows.interval]
  apply WhirHonestStableRows.linear
  unfold WhirHonestCompletionTable.seedRows at seed
  exact of_decide_eq_true (of_decide_eq_true seed j)

variable (route : Digest → ι) (wires : Digest → Wiring t.c.m t.claim.n)
    (ok : ∀ r, check (design t route wires) r = true)
    (fields : Roots → Fields t.c.index t.c.k) (v : ℕ → K)

theorem transfer (upper : ∀ r, gates t.claim (wires r) ≤ count (route r))
    (valid : rows t count = true) (r : Digest) :
    let i := build (design t route wires) ok
    WhirHonestStableRows.test (fixed i) (plans i r) r = true := by
  intro i
  have room := ok r
  rw [check,decide_eq_true_eq] at room
  let job := (t.seed (route r)).base.job
  have span := compiled (gateEnd job) t.claim (wires r) t.aux room.1
  change WhirHonestStableRows.check t.aux job.layout.plan.template (gateEnd job)
    ((WhirPbsCompiler.compile t.claim (WhirPbsHonest.honest t.claim t.aux
      (WhirHonestGateLayout.wiring (gateEnd job) t.claim (wires r)))).mul.map fun p => p.idx.val) = true
  rw [span.indices]
  unfold rows at valid
  exact raised _ _ _ _ _ (upper r) (of_decide_eq_true valid (route r))

theorem table (upper : ∀ r, gates t.claim (wires r) ≤ count (route r))
    (pass : test t l aux count = true) :
    law (failure (build (design t route wires) ok) aux l fields v) ≤ 1 / 2^128 := by
  simp only [test,decide_eq_true_eq] at pass
  obtain ⟨tries,routes,valid,grind,w0,w3,cost⟩ := pass
  refine WhirHonestStableEstimate.calibrated (build (design t route wires) ok) aux l fields v
    tries routes (transfer t count route wires ok upper valid) grind w0 w3
    (maximum t) (selected t route wires ok) ?_
  rw [formula]
  exact cost

theorem perDigest (pass : (dynamicTest t && test t l aux (fun _ => gateLimit t.claim)) = true) :
    Reliable l aux v (dynamicWires t route wires) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (dynamicWires t route wires).valid room
  exact ⟨room,table t l aux _ route wires ok fields v (fun r => gateBound t.claim (wires r)) price⟩

theorem perEntry (w : ι → Wiring t.c.m t.claim.n)
    (pass : (staticTest t w && test t l aux (fun j => gates t.claim (w j))) = true) :
    Reliable l aux v (fixedWires t route w) fields := by
  obtain ⟨room,price⟩ := Bool.and_eq_true_iff.mp pass
  have ok := (fixedWires t route w).valid room
  exact ⟨room,table t l aux _ route (w ∘ route) ok fields v (fun _ => le_rfl) price⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStableTable
