module
public import FormalProof4FHE.HasteBoots.HayateStack

@[expose] public section
/-!
# Recovering the original and virtual lookup columns

Each column is an affine expression in source blocks. A single
coefficient of one gives an ordinary source, and repeated addresses
allow the registry to share rows. Both the affine expression and the
route use the same ordered evaluation vector. It suffices to open one
representative of identical received words. The common agreement set
forces equality of the corresponding decoded polynomials.
-/
namespace FormalProof4FHE.HasteBoots.HayateRegistry

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateBundles (Tuple)
open HayateSparse (Trace)
open HayateCubic (Pool Point)
open HayateGkr (Data Output)
open HayatePullback (Pull concat get reconstruct)
open HayateStage (Stage)
open HayateStack (Layout stack)
open HayateOpening (weights)
open Finset (range sum_congr)
open HayateScript HayateChecks
open WhirSharedSumcheck (folds)
open WhirBatchFold (Bank)
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {d g r n j : ℕ} {bs : List Bool} {log : Log}

theorem same_row {code : HayateBundles.Code n d} {ys : HayateBundles.Matrix n r}
    {u : Tuple r} (mem : u ∈ code.list ys) {i j : Fin r} (eq : ys i = ys j) :
    Trace.rows (d := d) u i = Trace.rows (d := d) u j := by
  obtain ⟨deg,s,sz,agree⟩ := (code.mem _ _).mp mem
  have bound : 2^d ≤ code.threshold := (WhirClassicalRounds.numeric code.check.cert).1.1
  have pos : 0 < 2^d := by positivity
  have e : u i = u j := by
    apply WhirIncidence.unique_on code.xs (ys j) code.inj s (D := 2^d-1) (by omega)
      (Nat.le_sub_one_of_lt (deg i)) (Nat.le_sub_one_of_lt (deg j))
    · exact fun x hx => (agree x hx i).trans (congrFun eq x)
    exact fun x hx => agree x hx j
  simp only [Trace.rows,e]

structure Column (g : ℕ) where
  constant : K
  count : ℕ
  scales : Fin count → K
  route : Fin count → ℕ → HayatePullback.Map g

namespace Column

variable (c : Column g)

def row (d : ℕ) (p : Layout) (a : Bank K g) : Row := fun l => c.constant +
  ∑ i, c.scales i * stack p.split p.gates (fun b => concat d (c.route i b) a) l

def value (p : Layout) (xs : List K) (d : ℕ) (v : Fin g → K) := c.constant +
  ∑ i, c.scales i * ∑ b ∈ range (2^p.gates), weights (p.index xs) b *
    folds ((p.point xs).drop d) (fun l => get (c.route i b l) v) 0

theorem eval (p : Layout) (xs : List K) (fits : p.split + p.gates ≤ xs.length)
    (hd : d ≤ (p.point xs).length) (a : Bank K g) (v : Fin g → K)
    (ok : ∀ i, v i = folds ((p.point xs).take d) (a i) 0) :
    c.value p xs d v = folds xs (c.row d p a) 0 := by
  refine Eq.trans ?_ (HayateGkr.linear xs c.constant c.scales
    (fun i => stack p.split p.gates (fun b => concat d (c.route i b) a)) 0).symm
  unfold value
  congr 1
  apply sum_congr rfl
  intro i _
  rw [p.eval xs fits]
  apply congrArg (c.scales i * ·)
  apply sum_congr rfl
  intro b _
  have eq := reconstruct ((p.point xs).take d) ((p.point xs).drop d) (c.route i b) a v ok
  rw [List.take_append_drop,List.length_take,min_eq_left hd] at eq
  rw [eq]

end Column

/-- The source geometry and table contents precede all GKR challenges. -/
structure Lookup (g n : ℕ) where
  degree : ℕ
  columns : degree ≤ 2
  entries : ℕ
  bound : entries ≤ 1024
  table : HayateLookup.Rows K entries degree
  mult : Fin entries → ℕ
  size : ∑ l, mult l = 2^n
  source : Fin (degree+1) → Column g

structure Registry (r d g j n : ℕ) where
  addr : Fin g → Fin r
  tasks : Fin (j+1) → Lookup g (n+1)
  path : HayateProductTree.Path (j+1) n
  width : j+1 ≤ 18
  height : n+1 ≤ 31
  layout : Layout
  fit : layout.split + layout.gates ≤ n+1
  split : d ≤ (n+1)-layout.gates

namespace Registry

variable (a : Registry r d g j n)

def rows (u : Tuple r) : Bank K g := fun i => Trace.rows (d := d) u (a.addr i)

def data : Data (Tuple r) j n :=
  ⟨fun l =>
    let t := a.tasks l
    ⟨t.degree,t.columns,t.entries,t.bound,t.table,t.mult,t.size,
      fun u h => (t.source h).row d a.layout (a.rows u)⟩,a.path,a.width,a.height⟩

def low (x : Point (n+1)) := (a.layout.point (List.ofFn x)).take d

/-- Public interpretation of normalized BatchFold requests at the
    terminal point. Aliases must have identical frozen words. -/
structure View (a : Registry r d g j n) (bs : List Bool) (x : Point (n+1)) where
  stage : Stage d r bs
  pull : Fin g → Pull stage.terms stage.queries stage.width
  weights : ∀ i, (pull i).matchesAt stage.batch.req (a.low x)

namespace View

variable {a} {x : Point (n+1)} (v : View a bs x)

/-- Check the frozen words of the reached stage. Pulls and requests
are unchanged when we reconstruct those words in the final cache. -/
def addresses (t : Stage d r bs) :=
  ∀ i, t.ys (v.stage.batch.req.addr (v.pull i).slot) = t.ys (a.addr i)

def values : a.data.Values := fun l h =>
  ((a.tasks l).source h).value a.layout (List.ofFn x) d
    (fun i => (v.pull i).value v.stage.batch.req)

def trueFor (u : Tuple r) :=
  ∀ i j, v.stage.batch.req.claims i j =
    v.stage.batch.req.values (Trace.rows (d := d) u) d i j

theorem authentic (out : Output j n) (v : View a bs out.tree.point) {u : Tuple r}
    (located : v.addresses v.stage) (mem : u ∈ v.stage.code.list v.stage.ys) (claims : v.trueFor u) :
    a.data.authentic v.values out u := by
  have fit : a.layout.split + a.layout.gates ≤ (List.ofFn out.tree.point).length := by
    simpa using a.fit
  have hd : d ≤ (a.layout.point (List.ofFn out.tree.point)).length := by
    rw [a.layout.length _ fit,List.length_ofFn]
    exact a.split
  have len : (a.low out.tree.point).length = d := by
    rw [low,List.length_take,min_eq_left hd]
  intro l h
  apply ((a.tasks l).source h).eval a.layout _ fit hd (a.rows u)
  intro i
  have eq := (v.pull i).eval v.stage.batch.req (Trace.rows (d := d) u)
    _ (v.weights i) (by rw [len]; exact claims _)
  rw [same_row mem (located i)] at eq
  exact eq

end View

end Registry

/-- The word list is fixed before the lookup challenges are drawn.
    All later stages must use that same list. -/
structure Statement (r d g j n : ℕ) (bs : List Bool) where
  pool : Pool (Tuple r)
  registry : Registry r d g j n
  view : ∀ out : Output j n, Registry.View registry bs out.tree.point
  located : ∀ out, (view out).addresses (view out).stage
  same : ∀ out, (view out).stage.code.list (view out).stage.ys = pool.list

def calls (j n d : ℕ) (bs : List Bool) := HayateGkr.calls j n ++ HayateStage.calls d bs

namespace Statement
variable (s : Statement r d g j n bs)

def valid (out : Output j n) :=
  ∃ u ∈ s.pool.list, s.registry.data.valid u ∧ (s.view out).trueFor u

def verify : Script (Output j n × Prop) (calls j n d bs) :=
  (HayateGkr.Data.play s.pool s.registry.data).bind fun out =>
  ((s.view out).stage.verify).map fun opened =>
    (out,HayateGrand.retry s.registry.data.tasks out.coins ∨
      out.tree.ok ∧ s.registry.data.terminal (s.view out).values out ∧ opened)

theorem recover {res : Output j n × Prop} (safe : Safe log)
    (run : Runs log s.verify res) (accept : res.2) : s.valid res.1 := by
  obtain ⟨out,hr,rest⟩ := run.bind
  obtain ⟨ok,hp,rfl⟩ := rest.map
  have ⟨clean,good⟩ := HayateGkr.Data.recover s.pool s.registry.data safe hr
  obtain ⟨tree,eq,opened⟩ := accept.resolve_left clean
  obtain ⟨u,hu,claims⟩ := (s.view out).stage.recover safe hp opened
  have auth := Registry.View.authentic out (s.view out) (s.located out) hu claims
  rw [s.same] at hu
  exact ⟨u,hu,good u hu _ tree eq auth,claims⟩

end Statement
end
end FormalProof4FHE.HasteBoots.HayateRegistry
