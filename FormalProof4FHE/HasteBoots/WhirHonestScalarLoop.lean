module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarTests
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSumcheck

@[expose] public section
/-! Track the transcript start in an actual fold. Each completed alpha
advances the same transcript and supplies both the layer and slot test. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarLoop
open InputIndexedOracle NativeTranscript Finset
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirAgreement WhirCosetEvaluation WhirFoldTransfer
open WhirOodBinding (Root row put Holds Pulled canonical)
open WhirMainInner (Reader Round)
open WhirPublicRounds (message frame Poly values decode)
open WhirSharedSumcheck (State folds alphaTag gammaTag boolean backward dot shift_back)
open WhirPriorScalars (Ready)
open WhirGamma (completed)
open WhirSharedMachine (shared)
open WhirHonestAdaptiveSumcheck (extend)
open WhirHonestScalarTests (Alpha Gamma)
open scoped Classical
noncomputable section

variable {b k d : ℕ} (pr : Digest) (a : Reader b) (u : World) (log : List Observation)
    (round : ℕ) (src : Root (d+k))

def Loop : (h : ℕ) → (Cube h → Fin (2^b) → K) → (Fin h → K) →
    List K → Input → State K → Input → State K → Prop
  | 0, _, _, _, pre, s, last, e => pre = last ∧ s = e
  | h+1, f, α, past, pre, s, last, e =>
    ∃ (p : Poly) (post : Input) (v : WhirPriorScalars.View a.r),
      let key := pre ++ frame round past.length p
      Ready pr key a.plan u v ∧ a.read key v = ⟨h,f⟩ ∧
      (∀ i, a.states i key v = put s (folds past (row src i))) ∧
      boolean (values p) = s.sigma ∧
      completed pr alphaTag key post (α 0) (shared u) log ∧
      Loop h (reduce f (α 0)) (Fin.tail α) (past ++ [α 0]) post (s.next (values p) (α 0)) last e

variable (w : K) (A : ℕ)

private theorem empty {I : Type} (C : I → Submodule K (Fin (2^b) → K))
    (f : Cube 0 → Fin (2^b) → K) (α : Fin 0 → K) : α ∉ tensorBad C 0 f := by
  intro hit
  obtain ⟨i,hi,j,miss⟩ := (mem_filter.mp hit).2
  have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
  rw [eq] at miss
  exact miss hi

theorem backwardLoop (safe : Alpha pr a w k d A u log)
    (h : ℕ) (f : Cube h → Fin (2^b) → K) (α : Fin h → K)
    (past : List K) (pre : Input) (s : State K) (last : Input) (e : State K)
    (size : s.size = 2^(d+h)) (head : pre.head? = some 0)
    (run : Loop pr a u log round src h f α past pre s last e) :
    e.size = 2^d ∧
    α ∉ tensorBad (WhirAgreement.code (domain (w^(2^k)) b) (2^d-1) (blocks A k)) h f ∧
    ∀ i, (put e (folds (past ++ List.ofFn α) (row src i))).Correct →
      (put s (folds past (row src i))).Correct := by
  induction h generalizing past pre s with
  | zero =>
    rw [Loop] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨size,?_,by simp⟩
    exact empty _ _ _
  | succ h ih =>
    rw [Loop] at run
    obtain ⟨p,post,v,ready,read,states,check,done,tail⟩ := run
    have key := extend head (List.prefix_append _ (frame round past.length p))
    have next := extend key (WhirGateLoop.receipt done).2
    rw [← Nat.add_assoc,pow_succ] at size
    have half : s.size / 2 = 2^(d+h) := by omega
    obtain ⟨len,clean,earlier⟩ := ih _ _ _ _ (s.next (values p) (α 0)) half next tail
    have layer := safe.1 _ _ _ key done v ready
    rw [read] at layer
    refine ⟨len,fun hit => clean (descend _ f α hit layer),?_⟩
    intro i ok
    have test := safe.2 i _ _ _ key done v ready
    unfold WhirHonestScalarTests.gap at test
    rw [states,decode] at test
    apply backward (put s (folds past (row src i))) _ (α 0) _ check test
    · rw [List.ofFn_succ] at ok
      have step := earlier i
      rw [List.append_assoc,List.singleton_append,WhirFinalWeights.joined past [α 0]] at step
      exact step ok
    · change 2 * (s.size / 2) = s.size
      omega

def Block (word : Fin (2^b) → WhirCosetFold.Block K k) (α : Fin k → K) (s e : State K) :=
  ∃ (round : ℕ) (pre last : Input), pre.head? = some 0 ∧ s.size = 2^(d+k) ∧
    Loop pr a u log round src k (vertices (inverses w k) word) α [] pre s last e

theorem block (safe : Alpha pr a w k d A u log)
    (width : b+k ≤ 20) (pos : 0 < b+k) (half : w^(2^(b+k-1)) = -1) (lo : 2^(d+k) ≤ A)
    {word : Fin (2^b) → WhirCosetFold.Block K k} {α : Fin k → K} {s e : State K}
    (run : Block pr a u log src w word α s e) :
    (∀ target, A ≤ (sample w d word α target).card * 2^k → close w d A word α target) ∧
    ∀ target, Pulled src α target → (put e target).Correct → Holds src s := by
  obtain ⟨r,pre,last,head,size,h⟩ := run
  obtain ⟨len,clean,earlier⟩ := backwardLoop pr a u log r src w A safe k _ α [] pre s last e size head h
  constructor
  · intro target hit
    have ap : 0 < A := lt_of_lt_of_le (by positivity) lo
    exact recover_close (extract WhirGoldFour.two (by omega) pos half (needed lo) word α
      clean target ((blocks_iff ap).mpr hit)) hit
  · intro target pull ok
    obtain ⟨i,near,eq⟩ := canonical pull
    refine ⟨i,near,earlier i ?_⟩
    change dot e.size (folds (List.ofFn α) (row src i)) e.weight = e.sigma
    change dot e.size target e.weight = e.sigma at ok
    rw [← ok,dot,dot,len]
    exact sum_congr rfl (fun j hj => by rw [eq j (mem_range.mp hj)])

def Shifted {S R : Type} {q : ℕ} (c : Round S R q b k d) (i : WhirCandidateLedger.Slot)
    (s : WhirSharedSumcheck.Shift) (γ : K) :=
  ∃ (key post : Input) (v : WhirPriorScalars.View c.r), key.head? = some 0 ∧ Ready pr key c.plan u v ∧ c.shifts i key v = s ∧
    completed pr gammaTag key post γ (shared u) log ∧ s.count ≤ 107

theorem shift {S R : Type} {q : ℕ} (c : Round S R q b k d) (safe : Gamma pr c u log)
    {i : WhirCandidateLedger.Slot} {s : WhirSharedSumcheck.Shift} {γ : K}
    (h : Shifted pr u log c i s γ) :
    (s.next γ).Correct → s.base.Correct ∧ s.Points := by
  obtain ⟨key,post,v,head,ready,rfl,done,le⟩ := h
  exact shift_back _ _ (fun hit => safe i key post γ head done v ready ⟨le,hit⟩)

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarLoop
