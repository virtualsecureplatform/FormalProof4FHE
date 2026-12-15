module
public import FormalProof4FHE.HasteBoots.WhirGkrRewind
public import FormalProof4FHE.HasteBoots.LookupSourceFlattening

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGkrTree
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrLayout (Chain Checks)
open WhirGkrLayer (Endpoints)
open WhirGkrTerminal (Column compression Data req challenge expected point Valid trueValues)
open WhirLiftSource (Tables)
open WhirGkrRewind (Table Level tree Clean Exact foldedAt report)
open WhirPulled (Shape lift mle)
open ExtensionQuery (evaluate)
open ExtensionLookupIdentity (evaluate_add evaluate_const evaluate_mul evaluate_sum)
open LookupSourceFlattening (flatten sourceTruth_eq_evaluate)
noncomputable section

variable {k n m : ℕ} {s : Setup}

def full (sh : Shape k) (t : WhirPulled.Table sh) : Table k :=
  (show sh.bits + sh.vars = k by rw [Nat.add_comm,sh.size]) ▸
    (fun cell : MatrixFold.Cube (sh.bits+sh.vars) => lift (flatten sh.width t cell))

theorem scalar (sh : Shape k) (t : WhirPulled.Table sh) (x : Fin k → K) :
    evaluate k x (full sh t) = mle sh x t := by
  revert t x
  rcases sh with ⟨b,p,v,w,h⟩
  have size : b+v = k := (Nat.add_comm _ _).trans h
  cases size
  intro t x
  have eq := sourceTruth_eq_evaluate w x t
  rw [ExtensionLookupTerminal.source_tensor] at eq
  exact eq.symm

theorem compress {D : Type} (x : Fin k → K) (t : D → Table k) (y : K) (col : Column D) :
    evaluate k x (fun u => compression y (fun i => t i u) col) =
      compression y (fun i => evaluate k x (t i)) col := by
  cases col with
  | tuple w slot =>
    simp only [compression]
    exact (evaluate_sum x (fun i u => y^i.val * t (slot i) u)).trans
      (Finset.sum_congr rfl (fun i _ => evaluate_mul x _ _))
  | affine off w terms =>
    simp only [compression,evaluate_add,evaluate_const]
    congr 1
    exact (evaluate_sum x (fun i u => lift (terms i).1 * t (terms i).2 u)).trans
      (Finset.sum_congr rfl (fun i _ => evaluate_mul x _ _))

variable (c : Chain s n m) (d : Data s) (t : Tables d) (a : Memory)

def leaf : Level s (s.layers+1) :=
  fun i => ![fun u => if (FlatMatrixFold.index _ u).val < d.logical (req i) then 1 else 0,
    fun u => expected c d i (fun r => full d.shape (t (d.bank.root r)) u)]

theorem den (i : Row s) :
    evaluate _ (point c) (leaf c d t i 1) = expected c d i (trueValues c d t) := by
  change evaluate _ _ (fun u => (challenge c i).2 + compression (challenge c i).1
    (fun r => full d.shape (t (d.bank.root r)) u) (d.columns (req i))) = _
  rw [evaluate_add,evaluate_const,compress (point c) (fun r => full d.shape (t (d.bank.root r)))]
  simp only [scalar,expected]
  rfl

def Root :=
  Exact c a 0 (Nat.zero_le _) (tree (leaf c d t) 0 (Nat.zero_le _))

theorem recover (ok : ∀ i, Endpoints c i a) (checks : ∀ i, Checks c i)
    (clean : Clean c a (leaf c d t)) (valid : Valid c d a)
    (auth : ∀ i, WhirGkrTerminal.sum c i a 1 = expected c d i (trueValues c d t)) :
    Root c d t a := by
  apply WhirGkrRewind.recover _ _ _ ok checks clean
  funext i l
  fin_cases l
  · exact valid.num i
  · exact (auth i).trans (den c d t i).symm

open WhirGkrRewind (parent branch)
def ratio (v : Level s k) (i : Row s) :=
  ∑ u, v i 0 u / v i 1 u

def Nonzero (v : Level s k) (i : Row s) := ∀ u, v i 1 u ≠ 0

theorem split (v : Level s (k+1)) (i : Row s) (nz : Nonzero (parent v) i) :
    Nonzero v i ∧ ratio (parent v) i = ratio v i := by
  have h (u : MatrixFold.Cube k) : v i 1 (false,u) * v i 1 (true,u) ≠ 0 := nz u
  constructor
  · rintro ⟨b,u⟩
    cases b
    · exact left_ne_zero_of_mul (h u)
    · exact right_ne_zero_of_mul (h u)
  · unfold ratio
    change _ = ∑ u : Bool × MatrixFold.Cube k, v i 0 u / v i 1 u
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    change (v i 0 (false,u)*v i 1 (true,u) + v i 0 (true,u)*v i 1 (false,u)) /
      (v i 1 (false,u) * v i 1 (true,u)) = _
    have h0 := left_ne_zero_of_mul (h u)
    have h1 := right_ne_zero_of_mul (h u)
    field_simp
    ring

theorem descend (v : Level s (s.layers+1)) (i : Row s)
    (nz : Nonzero (tree v 0 (Nat.zero_le _)) i) :
    Nonzero v i ∧ ratio (tree v 0 (Nat.zero_le _)) i = ratio v i := by
  have go (l : ℕ) (h : l ≤ s.layers) :
      Nonzero (tree v l h) i ∧ ratio (tree v 0 (Nat.zero_le _)) i = ratio (tree v l h) i := by
    induction l with
    | zero => exact ⟨nz,rfl⟩
    | succ l ih =>
      have prev := ih (by omega)
      rw [branch (j := ⟨l,h⟩)] at prev
      have next := split _ i prev.1
      exact ⟨next.1,prev.2.trans next.2⟩
  simpa only [WhirGkrRewind.root_leaf] using go s.layers le_rfl

open WhirTopFraction (cells rational registration)
open WhirAuxBuilder (unmask)

theorem fraction (h : Root c d t a) (i : Row s)
    (ok : WhirTopFraction.Valid (cells s c.stage.top i) a) :
    Nonzero (leaf c d t) i ∧ rational (cells s c.stage.top i) a = ratio (leaf c d t) i := by
  let v := tree (leaf c d t) 0 (Nat.zero_le _)
  let x := cells s c.stage.top i
  have p0 : unmask a x.p0 = v i 0 (false,()) := congrFun (h i) 0
  have p1 : unmask a x.p1 = v i 0 (true,()) := congrFun (h i) 1
  have q0 : unmask a x.q0 = v i 1 (false,()) := congrFun (h i) 2
  have q1 : unmask a x.q1 = v i 1 (true,()) := congrFun (h i) 3
  have nz : Nonzero v i := by
    rintro ⟨b,⟨⟩⟩
    cases b
    · rw [← q0]
      exact ok.nz0
    · rw [← q1]
      exact ok.nz1
  obtain ⟨bottom,eq⟩ := descend _ i nz
  refine ⟨bottom,Eq.trans ?_ eq⟩
  change rational x a = ∑ u : Bool × Unit, v i 0 u / v i 1 u
  rw [rational,p0,p1,q0,q1,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [add_comm]
  rfl


open WhirLookupLayout (assignment count)
open WhirMultiplicity (rhs)

def Identity (b : Memory) :=
  (∀ i, Nonzero (leaf c d t) i) ∧
  ∀ j : Fin (count s.keys),
    rhs (registration s c.stage.top c.stage.draws c.stage.delta) a b j =
      ∑ i : Row s, if assignment s.keys i = j then ratio (leaf c d t) i else 0

theorem identity (b : Memory)
    (top : WhirTopFraction.Result a s c.stage.top c.stage.draws c.stage.delta b)
    (h : Root c d t a) : Identity c d t a b := by
  have eq (i : Row s) := fraction c d t a h i (top.fractions i)
  refine ⟨fun i => (eq i).1,?_⟩
  intro j
  refine (top.identity j).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [(eq i).2]

open WhirLiftPhysical (Physical tables folded)
open WhirLiftSource (Lift Rep entry)
open WhirPulled (clear)

theorem failure (b : Memory) (z : Lift c d) (v : Physical c d z)
    (top : WhirTopFraction.Result a s c.stage.top c.stage.draws c.stage.delta b)
    (ok : ∀ i, Endpoints c i a) (checks : ∀ i, Checks c i)
    (valid : Valid c d a) (transfer : WhirLiftTerminal.Transfer c d z a)
    (bad : ¬ Identity c d (tables c d z v) a b) :
    ¬ Clean c a (leaf c d (tables c d z v)) ∨
    ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
      folded c d z v i j lane ≠ clear (entry (z.rows i) j) a lane := by
  by_cases clean : Clean c a (leaf c d (tables c d z v))
  · right
    by_contra no
    apply bad
    apply identity _ _ _ _ _ top
    apply recover _ _ _ _ ok checks clean valid
    intro i
    by_contra ne
    exact no (WhirLiftPhysical.transfer c d z v a transfer i ne)
  · exact .inl clean


def Reduction (z : Lift c d) (b : Memory) :=
  ∀ v : Physical c d z, ¬ Identity c d (tables c d z v) a b →
    ¬ Clean c a (leaf c d (tables c d z v)) ∨
    ∃ i : Rep d, ∃ j : Fin (z.count i), ∃ lane,
      folded c d z v i j lane ≠ clear (entry (z.rows i) j) a lane

variable {br ks : Setup}
open WhirLiftTerminal (Stage jobs Sound)

open InputIndexedOracle NativeTranscript
open WhirTerminalMachine (Logged design Seen)
open WhirGkrLink (Checked)
open WhirGkrCircuit (registered Verified)
open WhirGkrTerminal (Valid)
open WhirLookupRegistration (Prelude before)
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirForkExecution (Check)
open WhirMultiplicity (prepare publicData circuit)
open WhirForkVerifier (Machine Result Wire Output pipeline stage inst)
open WhirGateLayout (terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirCacheAgreement (oldAt)
open WhirEtaBase (Extraction cross)
open WhirDeltaGroups (Separated)

variable {index g : ℕ} (pr : Digest) (fuel attempts : ℕ) (mode : Prelude br ks index k)
    (stages : WhirAuxFork.Parent → Stage br ks n m k)
variable (ctx : Digest)
variable [NeZero k] (q : ℕ) (after : WhirAuxFork.Parent → Wire k → Output k → Check Unit)
theorem machine (link : Logged pr fuel attempts mode (jobs stages))
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q +
        (q : ENNReal) * (1 / 2^174) ∧
      ∀ w ∉ exc, ∀ (a : WhirAuxFork.Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx (registered (design (jobs stages)))
        let program := pipeline pr pub (prepare (registered (design (jobs stages))) (before pr fuel attempts br ks mode)) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (registered (design (jobs stages)) a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        Seen pr fuel w (history machineStep q program w).2 (jobs stages a) ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).left ∧
        Checked pr fuel attempts w (history machineStep q program w).2 (design (jobs stages) a).right ∧
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Separated (registered (design (jobs stages)) a).br 1 (e.base 0) (e.base 1) ∧
          Separated (registered (design (jobs stages)) a).ks 2 (e.base 0) (e.base 2) ∧
          Verified (design (jobs stages) a) (e.base 0) (e.base 1) (e.base 2) ∧
          Valid (design (jobs stages) a).left (jobs stages a).layout.left.data (e.base 0) ∧
          Valid (design (jobs stages) a).right (jobs stages a).layout.right.data (e.base 0) ∧
          Sound (stages a) (e.base 0) ∧
          Reduction _ _ (e.base 0) (stages a).left (e.base 1) ∧
          Reduction _ _ (e.base 0) (stages a).right (e.base 2) := by
  obtain ⟨exc,size,good⟩ := WhirLiftTerminal.machine pr fuel attempts mode stages ctx q after link markers cfg hq
  refine ⟨exc,size,?_⟩
  intro u out par p o pub prog st done old data i circ aux P run
  obtain ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound⟩ :=
    good u out par p o done run
  refine ⟨seen,l,r,metadata,e,cross',term,zero,ok,left,right,verified,bl,kl,sound,?_,?_⟩
  · exact fun v => failure _ _ _ _ (stages par).left v verified.brTop verified.brLayers l.steps bl sound.1
  · exact fun v => failure _ _ _ _ (stages par).right v verified.ksTop verified.ksLayers r.steps kl sound.2

end
end FormalProof4FHE.HasteBoots.WhirGkrTree
