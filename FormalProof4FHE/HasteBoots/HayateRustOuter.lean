module
public import FormalProof4FHE.HasteBoots.HayateRustReader
public import FormalProof4FHE.HasteBoots.HayateStatementReader

@[expose] public section
/-!
# Reading a declaration before the WHIR instance arrives

The opening begins with sparse checks. The statement reader supplies
zero for the outer WHIR context until its frame is on the active child.
The commitment list, row positions and matrix digest are already fixed.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOuter

open NativeRootMessage (Digest)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid Good Checked stages stageAt column)
open HayateDeferredOrder (Stage Column Stages)
open HayateDeferredParser (readEntry decode dimension)
open HayateHistory (Page)
open HayatePayload (child atSlot)
open HayateStatementReader (liftLabel plainLabel)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 22000

variable {r k : ℕ} {p : Plan r} {b : Bool} {z : Page} {ctx d : Digest}
    {u : Source p}
def outer (p : Plan r) (d : Digest) : Plan r :=
  ⟨p.count,{p.layout with ctx := d},p.size,p.fits⟩

def which (b : Bool) := if b then liftLabel else plainLabel
def instanceAt (z : Page) (b : Bool) := atSlot (child z) (which b) 0
def reading (p : Plan r) (b : Bool) (z : Page) : Plan r :=
  if instanceAt z b = none then outer p 0 else p

def move (u : Source p) (d : Digest) : Source (outer p d) :=
  ⟨u.claim,u.transforms,u.layout,u.physical⟩

theorem source (p : Plan r) (d ctx : Digest) (b : Bool) (z : Page) :
    readSource (outer p d) ctx b z = (readSource p ctx b z).map (move · d) := by
  unfold readSource
  have same : HayateDeferredBytes.claims (outer p d) ctx = HayateDeferredBytes.claims p ctx := rfl
  rw [same]
  cases HayateDeferredBytes.claims p ctx (if b then 0 else 1) z with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    cases HayateDeferredBytes.virtual z with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      cases b
      · rfl
      simp only [ite_true,HayateMessageRead.both]
      have rows : HayateDeferredBytes.rowMaps (outer p d) z = HayateDeferredBytes.rowMaps p z := rfl
      rw [rows]
      cases HayateDeferredBytes.rowMaps p z <;> cases HayateDeferredBytes.rows z <;> rfl

theorem valid : Valid (move u d) b ↔ Valid u b := by
  constructor <;> intro ok
  all_goals
    refine ⟨ok.mode,ok.nonempty,ok.questions,ok.values,ok.rows,ok.ntt,ok.grouped,ok.layout,?_⟩
    intro i
    have h := ok.stage i
    refine ⟨h.nonempty,h.unique,h.asked,h.shape,h.parent,h.rows,h.blocks,h.bounded,?_⟩
    intro j
    have c := h.checked j
    exact ⟨c.parent,c.rows,c.valid⟩
open WhirMultiProof (Raw baseValue)
open HayateGoldSix (K)
open HayateBase (up)
open HayateReadOpening (Entry)
open WhirProofBytes (Vec)

abbrev Indexed (A : Type) := Σ n, Fin n → A

def enumerate {A B : Type} (f : A → B) (xs : List A) : Indexed B :=
  ⟨xs.length,fun i => f xs[i.val]⟩

theorem enumerate_fn {A B : Type} {n : ℕ} (f : A → B) (a : Fin n → A) :
    enumerate f (List.ofFn a) = ⟨n,fun i => f (a i)⟩ := by
  generalize he : List.ofFn a = xs
  have len : xs.length = n := by rw [← he,List.length_ofFn]
  subst n
  refine congrArg (Sigma.mk xs.length) (funext fun i => congrArg f ?_)
  simpa [i.isLt] using congrArg (fun vs => vs[i.val]?) he.symm

/-- All addressing and lane data for a column, independent of the hash context. -/
structure Cells (r : ℕ) where
  height : ℕ
  index : Fin height → Fin r
  entries : List (Vec Raw)

def cells (c : Column p) : Cells r :=
  ⟨p.layout.rows c.table,p.global c.table,c.values⟩

structure Block (r : ℕ) where
  total : ℕ
  index : Fin total → Fin r
  values : Fin total → ℕ → K
  weight : ℕ → ℕ → K

def block (cols : Indexed (Cells r)) (weight : ℕ → ℕ → K) : Block r :=
  let heights := fun i => (cols.2 i).height
  let locate := (finSigmaFinEquiv (n := heights)).symm
  ⟨∑ i, heights i, fun j => (cols.2 (locate j).1).index (locate j).2,
    fun j i =>
      let values := (cols.2 (locate j).1).entries
      let lane := 8*(locate j).2.val+i%8
      up (baseValue (((values[i/8]?).bind fun v => v.val[lane]?).getD 0)),weight⟩

def view (n : ℕ) (s : Stage p) : Block r := block (enumerate cells s.columns) (s.weight n)

def recover (cols : Indexed (Block r)) (max : ℕ) : Entry r :=
  let heights := fun i => (cols.2 i).total
  let locate := (finSigmaFinEquiv (n := heights)).symm
  ⟨⟨cols.1,∑ i, heights i,max,8⟩,
    ⟨fun j => (locate j).1,fun j => (cols.2 (locate j).1).index (locate j).2,
      fun j s => (cols.2 s).weight j.val,
      fun j i => (cols.2 (locate j).1).values (locate j).2 i.val⟩⟩

theorem entry (a : Valid (move u d) b) (h : Valid u b) (n : ℕ) :
    (stages _ a).entry n = (stages _ h).entry n := by
  change recover (enumerate (view n) (stages _ a)) (stages _ a).qmax =
    recover (enumerate (view n) (stages _ h)) (stages _ h).qmax
  congr 1
  · rw [stages,stages,enumerate_fn,enumerate_fn]
    refine congrArg (Sigma.mk (HayateDeferredStages.count u)) (funext fun i => ?_)
    unfold view
    simp only [stageAt,enumerate_fn]
    rfl
  simp only [Stages.qmax,stages,List.map_ofFn]
  rfl
theorem parsed (u : Source p) :
    decode b k (move u d) = decode b k u := by
  unfold decode
  by_cases ok : Valid u b
  · have a : Valid (move u d) b := valid.mpr ok
    have size : (stages _ a).total = (stages _ ok).total :=
      congrArg (fun e => e.1.terms) (entry a ok 0)
    rw [dite_eq_left a,dite_eq_left ok,size,entry a ok]
  rw [dite_eq_right (mt valid.mp ok),dite_eq_right ok]

theorem requests (p : Plan r) (ctx : Digest) (z : Page) (b : Bool) (k : ℕ) :
    readEntry (reading p b z) ctx b k z = readEntry p ctx b k z := by
  unfold reading
  split
  · rw [readEntry,readEntry,source]
    cases readSource p ctx b z with
    | none => rfl
    | some u => exact parsed u
  rfl

theorem lifted (p : Plan r) (z : Page) :
    (reading p true z).lift (child z) = p.lift (child z) := by
  unfold reading
  split
  · next absent =>
      change atSlot (child z) "HasteBoots LiftWHIR multi-root v3" 0 = none at absent
      simp only [Plan.lift,HayatePayload.get,absent,Option.bind_none,Option.map_none]
  rfl

theorem plain (p : Plan r) (z : Page) (size : p.count = r)
    (size' : (reading p false z).count = r) :
    (reading p false z).plain (child z) size' = p.plain (child z) size := by
  unfold reading at *
  split at *
  · next absent =>
      change atSlot (child z) "WHIR shared multi-root instance v2" 0 = none at absent
      simp only [Plan.plain,HayatePayload.get,absent,Option.bind_none,Option.map_none]
  rfl

theorem answers (p : Plan r) (z : Page) :
    HayateReadOpening.answer (child z) (reading p true z) =
    HayateReadOpening.answer (child z) p := by
  unfold reading
  split <;> rfl
theorem rotate (p : Plan r) (z : Page) (k : ℕ) (ctx : Digest) :
    (fun i => (readEntry (reading p true z) ctx true k z).bind fun req =>
      HayateReadOpening.rotation (child z) (reading p true z) req i) =
    (fun i => (readEntry p ctx true k z).bind fun req =>
      HayateReadOpening.rotation (child z) p req i) := by
  simp only [requests,HayateReadOpening.rotation,lifted,answers]

theorem switch (p' p : Plan r) (z : Page) (k : ℕ) (ctx : Digest)
    (size' : p'.count = r) (size : p.count = r) (h : p' = reading p false z) :
    (fun i => (readEntry p' ctx false k z).bind fun req =>
      HayateReadOpening.switching (child z) p' size' req i) =
    (fun i => (readEntry p ctx false k z).bind fun req =>
      HayateReadOpening.switching (child z) p size req i) := by
  subst p'
  simp only [requests,HayateReadOpening.switching,plain p z size]
end
end FormalProof4FHE.HasteBoots.HayateRustOuter
