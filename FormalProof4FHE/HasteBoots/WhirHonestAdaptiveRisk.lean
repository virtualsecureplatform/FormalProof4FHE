module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderFixed
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePlan
public import FormalProof4FHE.HasteBoots.WhirHonestClean

@[expose] public section
/-! Bound scalar and nonce failure after installing the sampled package.
The two experiments use the same bounded selection and the same world. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan Output)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly early)
open WhirHonestFourRoots (Roots budget)
open WhirHonestCommitPlan (Fields)
open WhirHonestAdaptivePlan (Packet value cost result charge select bounded)
open WhirHonestRegistryPlacement (Within install original)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (br ks)
open WhirHonestHeader (draws finish)
open WhirHonestParent (seed)
open WhirHonestProver (throughEta start)
open WhirHonestPostReplay (Small)
open WhirHonestFixedSampling (commands)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open scoped Classical
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (recipes : Digest → InputPlan u)
    (fields : Roots → Fields u.base.index u.base.k) (v : ℕ → K) (p : Packet u)

def placed : {x : Output u // Within u p.root x} :=
  let x := p.pkg.getD (u.base.reg.template p.root)
  if ok : Within u p.root x then ⟨x,ok⟩ else ⟨_,original u p.root⟩

abbrev fixed := install u p.root (placed u p).1 (placed u p).2
abbrev b := br (fixed u p) (left p.plan)
abbrev d := ks (fixed u p) (right p.plan)

def scalar : OracleProgram.Program (WhirHonestDrawSelector.Task u.base.n u.base.m u.base.k) :=
  WhirHonestDrawHeader.choose aux l (compiled (fixed u p)) p.header.header
    u.aux (b u p) (d u p) v

def tail := WhirHonestEtaSelector.program aux l (compiled (fixed u p)) p.header.header
  u.aux (b u p) (d u p) v

def Success (w : World) := ∃ ns, Small g 267 ns ∧
  draws aux l w (compiled (fixed u p)) p.header.header u.aux (b u p) (d u p) v ns

def risk :=
  WhirHonestDrawSearch.risk u.base.fuel
    (WhirHonestDrawRisk.limit u.base.fuel (commands l u + budget l) u.base.k) +
  WhirHonestPostRisk.risk aux u.base.fuel (WhirHonestPostRisk.commands u.base.fuel
    (commands l u + WhirHonestEtaSelector.limit l (compiled u)) g)

private theorem tailCost (first : FirstOnly l) (w : World) :
    cost (tail aux l u v p) w ≤ WhirHonestEtaSelector.limit l (compiled u) :=
  WhirHonestEtaSelector.budget aux l (compiled (fixed u p)) p.header.header
    u.aux (b u p) (d u p) v w (early first)

private theorem postFail (c : WhirLogSelection.Case) (h : WhirHonestHeader.Header)
    (a B D : WhirOtp.Memory) (w : World) (first : FirstOnly l)
    (bad : ¬ ∃ ns, Small g 267 ns ∧
      WhirHonestDrawHeader.Remaining aux l c h a B D v w ns) :
    ∃ x, answer (WhirHonestEtaSelector.program aux l c h a B D v) w = some x ∧
      x.fuel = c.fuel ∧ ¬ WhirHonestPostRisk.Success aux w x := by
  let par := finish aux l w c h a B D
  let wire := seed aux l w c a B D
  cases found : answer (throughEta aux w c par a B D wire v) w with
  | none =>
    exfalso
    have lt : (0 : ℕ) < WhirHonestMining.cap g 267 := by
      unfold WhirHonestMining.cap
      positivity
    refine bad ⟨⟨0,0,0,0⟩,⟨lt,lt,lt,lt⟩,?_⟩
    intro fo run
    cases found.symm.trans run
  | some fo =>
    refine ⟨start c par a B D v fo.1 fo.2,?_,rfl,?_⟩
    · exact WhirHonestEtaSelector.hit aux l c h a B D v w (early first) fo found
    · rintro ⟨ns,small,good⟩
      refine bad ⟨ns,small,?_⟩
      intro other hit
      have same := Option.some.inj (found.symm.trans hit)
      subst other
      exact good

private theorem project {A : Type} (p : OracleProgram.Program A) (w : World) (x : A)
    (eq : (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 = x) :
    value p w = x := eq

private theorem move {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ) (w : World)
    {x y : WhirHonestDrawSelector.Task n m k} (eq : x = y)
    (ok : WhirHonestDrawRisk.good pr fuel w x) : WhirHonestDrawRisk.good pr fuel w y :=
  eq ▸ ok

private theorem getTask (c : WhirLogSelection.Case) (h : WhirHonestHeader.Header)
    (a B D : WhirOtp.Memory) (w : World) (first : FirstOnly l) :
    value (WhirHonestDrawHeader.choose aux l c h a B D v) w =
      WhirHonestDrawHeader.task aux l c h a B D v w :=
  project _ w _ (WhirHonestDrawHeader.selected aux l c h a B D v w (early first)).1

private theorem sampleTask (c : WhirLogSelection.Case) (h : WhirHonestHeader.Header)
    (a B D : WhirOtp.Memory) (w : World) :
    let _ := c.nz
    WhirHonestDrawRisk.good c.d c.fuel w (WhirHonestDrawHeader.task aux l c h a B D v w) →
      WhirHonestDraws.Samples c.d c.ctx (WhirHonestCompiled.spec c)
        (finish aux l w c h a B D) a B D (seed aux l w c a B D) c.fuel w aux.first.w v := by
  intro _ ok
  exact ok

private theorem fail (c : WhirLogSelection.Case) (h : WhirHonestHeader.Header)
    (a B D : WhirOtp.Memory) (w : World) (first : FirstOnly l)
    (ok : let _ := c.nz
          WhirHonestDrawRisk.good c.d c.fuel w
            (WhirHonestDrawHeader.task aux l c h a B D v w))
    (bad : ¬ ∃ ns, Small g 267 ns ∧ draws aux l w c h a B D v ns) :
    ∃ x, answer (WhirHonestEtaSelector.program aux l c h a B D v) w = some x ∧
      x.fuel = c.fuel ∧ ¬ WhirHonestPostRisk.Success aux w x := by
  apply postFail aux l v c h a B D w first
  rintro ⟨ns,small,rest⟩
  exact bad ⟨ns,small,sampleTask aux l v c h a B D w ok,rest⟩

private theorem after {A : Type} (pick : OracleProgram.Program A)
    (f : A → WhirForkExecution.Check WhirHonestChain.Setup) (w : World) :
    answer (OracleProgram.bind pick f) w = answer (f (value pick w)) w :=
  result pick f w

private theorem combine {A : Type} {n m k : ℕ} [NeZero k] (pr : Digest)
    (fuel cap i j : ℕ) (pick : OracleProgram.Program A)
    (sc : A → OracleProgram.Program (WhirHonestDrawSelector.Task n m k))
    (post : A → WhirForkExecution.Check WhirHonestChain.Setup)
    (done : A → World → Prop) (grind : g = 17 ∨ g = 18) (pos : 0 < fuel)
    (hp : ∀ w, cost pick w ≤ cap) (hs : ∀ z w, cost (sc z) w ≤ i)
    (ht : ∀ z w, cost (post z) w ≤ j)
    (transfer : ∀ z w, WhirHonestDrawRisk.good pr fuel w (value (sc z) w) →
      ¬ done z w → ∃ x, answer (post z) w = some x ∧ x.fuel = fuel ∧
        ¬ WhirHonestPostRisk.Success aux w x) :
    law {w | ¬ done (value pick w) w} ≤
      WhirHonestDrawSearch.risk fuel (WhirHonestDrawRisk.limit fuel (cap + i) k) +
      WhirHonestPostRisk.risk aux fuel (WhirHonestPostRisk.commands fuel (cap + j) g) := by
  have left := WhirHonestDrawRisk.bound pr fuel (OracleProgram.bind pick sc) (cap + i) pos
  have right := WhirHonestPostRisk.bound aux fuel (OracleProgram.bind pick post)
    (cap + j) grind pos
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add left right))
  intro w bad
  by_cases ok : WhirHonestDrawRisk.good pr fuel w (value (sc (value pick w)) w)
  · right
    refine ⟨?_,?_⟩
    · change cost (OracleProgram.bind pick post) w ≤ _
      rw [charge]
      exact Nat.add_le_add (hp w) (ht _ w)
    · simp only [after]
      exact transfer _ w ok bad
  · left
    refine ⟨?_,?_⟩
    · change cost (OracleProgram.bind pick sc) w ≤ _
      rw [charge]
      exact Nat.add_le_add (hp w) (hs _ w)
    · change ¬ WhirHonestDrawRisk.good pr fuel w (value (OracleProgram.bind pick sc) w)
      rw [result]
      exact ok

private theorem transfer (first : FirstOnly l) (w : World) :
    let _ : NeZero u.base.k := (compiled u).nz
    WhirHonestDrawRisk.good u.base.d u.base.fuel w (value (scalar aux l u v p) w) →
      ¬ Success aux l u v p w →
        ∃ x, answer (tail aux l u v p) w = some x ∧ x.fuel = u.base.fuel ∧
          ¬ WhirHonestPostRisk.Success aux w x := by
  intro _ ok
  let _ := (compiled (fixed u p)).nz
  have eq := getTask aux l v (compiled (fixed u p)) p.header.header u.aux (b u p) (d u p) w first
  exact fail aux l v (compiled (fixed u p)) p.header.header u.aux (b u p) (d u p) w first
    (move (compiled (fixed u p)).d (compiled (fixed u p)).fuel w eq ok)

private theorem scalarCost (first : FirstOnly l) (w : World) :
    cost (scalar aux l u v p) w ≤ budget l :=
  (WhirHonestDrawHeader.selected aux l (compiled (fixed u p)) p.header.header
    u.aux (b u p) (d u p) v w (early first)).2.le

theorem bound (first : FirstOnly l) (grind : g = 17 ∨ g = 18) (pos : 0 < u.base.fuel) :
    law {w | ¬ Success aux l u v (value (select aux l u recipes fields) w) w} ≤
      risk aux l u := by
  let _ : NeZero u.base.k := (compiled u).nz
  refine combine aux u.base.d u.base.fuel (commands l u) (budget l)
    (WhirHonestEtaSelector.limit l (compiled u)) (select aux l u recipes fields)
    (scalar aux l u v) (tail aux l u v) (Success aux l u v) grind pos
    (bounded aux l u recipes fields first) (fun z => scalarCost aux l u v z first)
    (fun z => tailCost aux l u v z first) (fun z => transfer aux l u v z first)

abbrev Family := Σ t : World, Packet (WhirHonestReaderFixed.fixed t u)

def installed (z : Family u) := Success aux l (WhirHonestReaderFixed.fixed z.1 u) v z.2

theorem taped (pick : OracleProgram.Program (Family u)) (first : FirstOnly l)
    (grind : g = 17 ∨ g = 18) (pos : 0 < u.base.fuel)
    (le : ∀ w, cost pick w ≤ commands l u) :
    law {w | ¬ installed aux l u v (value pick w) w} ≤ risk aux l u := by
  let _ : NeZero u.base.k := (compiled u).nz
  let f (z : Family u) := WhirHonestReaderFixed.fixed z.1 u
  let sc (z : Family u) : OracleProgram.Program
      (WhirHonestDrawSelector.Task u.base.n u.base.m u.base.k) := scalar aux l (f z) v z.2
  exact combine aux u.base.d u.base.fuel (commands l u) (budget l)
    (WhirHonestEtaSelector.limit l (compiled u)) pick sc
    (fun z => tail aux l (f z) v z.2) (installed aux l u v) grind pos le
    (fun z => scalarCost aux l (f z) v z.2 first)
    (fun z => tailCost aux l (f z) v z.2 first)
    (fun z => transfer aux l (f z) v z.2 first)

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveRisk
