module
public import FormalProof4FHE.HasteBoots.HayateRustSeries
public import FormalProof4FHE.HasteBoots.HayateLeafPages
public import FormalProof4FHE.HasteBoots.HayateLookupView
public import FormalProof4FHE.HasteBoots.HayateDrawCharges
public import FormalProof4FHE.HasteBoots.HayateRustAccess

@[expose] public section
/-!
# Execution of one role on consecutive segments of the source tape

The result uses the actual pool, both packed components, and the lookup
jobs from a single registry. The tree and the terminal check are evaluated
on the same replies. Only the first opening page is used for the leaf check.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustScript

open InputIndexedOracle (Input World)
open WhirMultiProof (Cache)
open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateLookupRequests (Spec)
open HayateGkr (Data Output)
open HayateRegistry (Registry)
open HayateRole (Role Result)
open HayateRebase (result)
open HayateBundles (Tuple)
open HayateCubic (Pool)
open HayateStage (Stage)
open HayateComponent (Component)
open HayateRustAccess (page)
open HayateTerminalLeaf (Check)
open HayateLeafPages (Equations)
open HayateScript (Script)
open HayateNative (Backend)
open scoped Classical
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {X Y A B : Type} {j n d r g k s : ℕ} {bs xs ys : List Bool}
    {w : World} {cache : Cache} {pkt : Data (Tuple r) j n} {z : Page}
    {spec : Fin (j+1) → Spec s} {lift : Bool} {f h l m : List Input}
    {db : Cache} {role : Role r d g j n bs X Y xs ys}
    {pool : Pool (Tuple r)} {a : Component pool d bs X xs}
    {c : Component pool d bs Y ys} {reg : Registry r d g j n}


theorem lookup_size {ds : List Input} (ok : List.Forall₂ HayateTypedInput.matchesDraw
    (HayateDrawPlan.lookup (j+1) n) ds) :
    ds.length = (HayateGkr.calls j n).length := by
  rw [← HayateDrawCharges.lookup,List.length_map,ok.length_eq]

theorem lookup_positive (j n : ℕ) : 0 < (HayateGkr.calls j n).length := by
  rw [HayateGkr.calls,List.length_append,List.length_replicate];omega

def Read (db : Cache) (ds : List Input) (test : ℕ → Page → Prop) :=
  ∀ i addr, ds[i]? = some addr → ∃ z, (HayateHistory.read addr).read db = some z ∧ test i z

theorem initial {test : ℕ → Page → Prop} (pos : 0 < l.length) (h : Read db l test) :
    ∃ z, test 0 z := by
  obtain ⟨pg,_,first⟩ := h 0 _ (List.getElem?_eq_getElem pos)
  exact ⟨pg,first⟩

theorem outer {test : ℕ → Page → Prop} (h : HayateRustSeries.Read db l test) :
    Read db l test := by
  intro i addr eq
  obtain ⟨pg,rd,_,seen⟩ := h i addr eq
  exact ⟨pg,rd,seen⟩

def At (db : Cache) (l : List Input) (i : ℕ) (pg : Page) :=
  ∃ addr, l[i]? = some addr ∧ (HayateHistory.read addr).read db = some pg

theorem single {test : ℕ → Page → Prop} {i : ℕ} (h : Read db l test)
    (eq : At db l i z) : test i z := by
  obtain ⟨addr,hit,read⟩ := eq
  obtain ⟨_,rd,ok⟩ := h _ _ hit
  obtain rfl := Option.some.inj (rd.symm.trans read)
  exact ok

def phases (f h l m : List Input) := f ++ (h ++ (l ++ m))

structure Sizes (f h l m : List Input) (d j n : ℕ) (bs xs ys : List Bool) : Prop where
  early : f.length = xs.length
  lookup : h.length = (HayateGkr.calls j n).length
  late : l.length = ys.length
  opening : m.length = (HayateStage.calls d bs).length

def play (a : Component pool d bs X xs) (reg : Registry r d g j n)
    (c : Component pool d bs Y ys)
    (view : ∀ (_ : X) (o : Output j n), Y → Registry.View reg bs o.tree.point)
    (same : ∀ x o y, (view x o y).stage.code.list (view x o y).stage.ys = pool.list) :
    Role r d g j n bs X Y xs ys :=
  ⟨pool,a,fun _ => reg,fun _ _ => c,view,same⟩

def eval (w : World) (pool : Pool (Tuple r)) (pkt : Data (Tuple r) j n)
    (a : Component pool d bs X xs) (c : Component pool d bs Y ys)
    (f h l m : List Input) : Result X Y j n :=
  ⟨a.play.run (f.map (page w) ++ (h ++ (l ++ m)).map (page w)),
    (pkt.play pool).run (h.map (page w) ++ (l ++ m).map (page w)),
    c.play.run (l.map (page w) ++ m.map (page w)), True⟩

variable {view : ∀ (_ : X) (o : Output j n), Y → Registry.View reg bs o.tree.point}
    {same : ∀ x o y, (view x o y).stage.code.list (view x o y).stage.ys = pool.list}

theorem played (eq : reg.data = pkt) (sizes : Sizes f h l m d j n bs xs ys) :
    result (play a reg c view same) ((phases f h l m).map (page w)) True =
      eval w pool pkt a c f h l m := by
  subst pkt
  have fst : xs.length = (f.map (page w)).length := by rw [List.length_map,sizes.early]
  have snd : (HayateGkr.calls j n).length = (h.map (page w)).length := by
    rw [List.length_map,sizes.lookup]
  unfold result Role.play HayateRole.calls phases eval
  rw [List.map_append,List.map_append,List.map_append,
    HayatePositions.bind,HayatePositions.bind,HayatePositions.bind,HayatePositions.map,
    fst,List.drop_left,snd,List.drop_left]
  rfl


theorem equations (view : ∀ (_ : X) (o : Output j n), Y → Registry.View reg bs o.tree.point)
    (same : ∀ x o y, (view x o y).stage.code.list (view x o y).stage.ys = pool.list)
    (eq : reg.data = pkt) (sizes : Sizes f h l m d j n bs xs ys)
    (first : ∀ rest, a.check (a.play.run (f.map (page w) ++ rest)))
    (mid : ∀ rest, let out := (pkt.play pool).run (h.map (page w) ++ rest)
      out.tree.ok ∧ Check spec z lift out)
    (last : ∀ rest, c.check (c.play.run (l.map (page w) ++ rest))) :
    Equations spec lift (play a reg c view same) ((phases f h l m).map (page w)) z := by
  unfold Equations
  rw [played eq sizes]
  exact .inr ⟨first _, (mid _).1, (mid _).2, last _⟩

theorem check_parts (sizes : Sizes f h l m d j n bs xs ys) :
    (phases f h l m).length = (HayateRole.calls j n d bs xs ys).length ∧
    (phases f h l m).drop (HayateOpeningIndex.beginAt xs j n ys) = m := by
  constructor
  · simp only [phases,HayateRole.calls,List.length_append,sizes.early,sizes.lookup,
      sizes.late,sizes.opening]
  unfold phases HayateOpeningIndex.beginAt
  simp only [← sizes.early,← sizes.lookup,← sizes.late,← List.drop_drop,List.drop_left]

open HayateCubic (Point)
open HayateBatchFold (Requests)
open HayatePullback (Pull)
open HayateGoldSix (K)
open HayateRebase (shift)

variable {t : Stage d r bs} {u : Point (n+1)}

/-- Away from the reached point, a role still needs a total view. The
    auxiliary request has the same word and a single equality weight.
    It is never used to justify the actual stage. -/
def otherRequest (reg : Registry r d g j n) (x : Point (n+1)) :
    Requests K 1 g r 1 1 :=
  ⟨fun _ => 0,reg.addr,fun _ _ => HayateOpening.weights (reg.low x),fun _ _ => 0⟩

def otherStage (reg : Registry r d g j n) (t : Stage d r bs)
    (small : g ≤ 320*1024+96) (x : Point (n+1)) : Stage d r bs where
  length := t.length
  code := t.code
  ys := t.ys
  stages := 1
  terms := g
  queries := 1
  width := 1
  batch := ⟨otherRequest reg x,fun _ => (0,0),fun _ => 0,small,by decide,by decide⟩
  opening := t.opening

def otherView (reg : Registry r d g j n) (t : Stage d r bs)
    (small : g ≤ 320*1024+96) (x : Point (n+1)) : Registry.View reg bs x where
  stage := otherStage reg t small x
  pull i := ⟨i,fun _ => 1⟩
  weights := by
    intro i l _
    change (∑ _ : Fin 1, (1 : K) * HayateOpening.weights (reg.low x) l) = _
    rw [Fin.sum_univ_one,one_mul]

def chooseView (reached : Registry.View reg bs u) (small : g ≤ 320*1024+96)
    (x : Point (n+1)) : Registry.View reg bs x :=
  if h : u = x then h ▸ reached else otherView reg reached.stage small x

theorem chooseView_same (reached : Registry.View reg bs u) (small : g ≤ 320*1024+96)
    (x : Point (n+1)) :
    let t := (chooseView reached small x).stage
    t.code.list t.ys = reached.stage.code.list reached.stage.ys := by
  unfold chooseView
  split
  · subst x; rfl
  rfl

theorem chooseView_at (reached : Registry.View reg bs u) (small : g ≤ 320*1024+96) :
    chooseView reached small u = reached := by simp [chooseView]


variable {layout : HayateStack.Layout}

def lookupPoint (w : World) (pool : Pool (Tuple r)) (pkt : Data (Tuple r) j n)
    (h l m : List Input) :=
  ((pkt.play pool).run (h.map (page w) ++ (l ++ m).map (page w))).tree.point

structure AtPoint (pool : Pool (Tuple r)) (t : Stage d r bs) (g : ℕ)
    (layout : HayateStack.Layout) (w : World) (pkt : Data (Tuple r) j n)
    (h l m : List Input) where
  registry : Registry r d g j n
  order : registry.layout = layout
  lookup : registry.data = pkt
  bound : g ≤ 320*1024+96
  seen : Registry.View registry bs (lookupPoint w pool pkt h l m)
  stageEq : seen.stage = t
  poolEq : t.code.list t.ys = pool.list

namespace AtPoint

variable (path : AtPoint pool t g layout w pkt h l m)

def backend (X Y : Type) : Backend r d g j n pool bs X Y layout where
  registry := fun _ => path.registry
  address := fun _ => path.order
  view := fun _ o _ => chooseView path.seen path.bound o.tree.point
  same := fun _ _ _ => (chooseView_same path.seen path.bound _).trans
    (by rw [path.stageEq,path.poolEq])

def script (a : Component pool d bs X xs) (c : Component pool d bs Y ys) :=
  play a path.registry c (path.backend X Y).view (path.backend X Y).same

theorem jobs (x : X) :
    ((path.script a c).registry x).data = pkt := path.lookup

theorem executed (sizes : Sizes f h l m d j n bs xs ys) :
    result (path.script a c) ((phases f h l m).map (page w)) True =
      eval w pool pkt a c f h l m := played path.lookup sizes

theorem at_stage (sizes : Sizes f h l m d j n bs xs ys) :
    let v := path.script a c
    let out := v.play.run ((phases f h l m).map (page w))
    (v.received out).stage = t := by
  let v := path.script a c
  let l' := (phases f h l m).map (page w)
  change (v.received (result v l' True)).stage = _
  rw [path.executed sizes]
  change (chooseView path.seen path.bound (lookupPoint w pool pkt h l m)).stage = _
  rw [chooseView_at,path.stageEq]

theorem linked (sizes : Sizes f h l m d j n bs xs ys)
    (early : a.linked (eval w pool pkt a c f h l m).x t)
    (late : c.linked (eval w pool pkt a c f h l m).y t) :
    let v := path.script a c
    let out := v.play.run ((phases f h l m).map (page w))
    let stage := (v.received out).stage
    shift t stage = t ∧ v.early.linked out.x stage ∧ (v.late out.x out.out).linked out.y stage := by
  have same := path.at_stage (a := a) (c := c) sizes
  dsimp only at same ⊢
  rw [same]
  refine ⟨rfl,?_⟩
  have eq := path.executed (a := a) (c := c) sizes
  rw [← eq] at early late
  exact ⟨early,late⟩

theorem checked (sizes : Sizes f h l m d j n bs xs ys)
    (first : ∀ rest, a.check (a.play.run (f.map (page w) ++ rest)))
    (mid : ∀ rest, let out := (pkt.play pool).run (h.map (page w) ++ rest)
      out.tree.ok ∧ Check spec z lift out)
    (last : ∀ rest, c.check (c.play.run (l.map (page w) ++ rest))) :
    Equations spec lift (path.script a c) ((phases f h l m).map (page w)) z :=
  equations _ _ path.lookup sizes first mid last

end AtPoint


open HayateLocations (Version count keyCount)
open HayateLookupPoint (full early jobs depth)
open HayatePayload (parent)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMultiplicity (Provided)
open HayateLookupRequests (main key)
open HayateLookupRead (rotation switching)
open HayateReadPhases (mid)
open HayateBranches (announced)

variable {v : Version} {e : ℕ}

def Played (w : World) (spec : Fin (j+1) → Spec s) (lift : Bool)
    (pkt : Data (Tuple r) j n) (h : List Input) (atOpening : Page → Prop) :=
  ∀ (pool : Pool (Tuple r)) (rest : List Tape),
    let o := (pkt.play pool).run (h.map (page w) ++ rest)
    o.tree.ok ∧ ∀ z, atOpening z → Check spec z lift o

def MainRead (db : Cache) (v : Version) (k e : ℕ) (h : List Input)
    (pkt : Data (Tuple (count v k)) 17 (20+e)) :=
  Read db h fun i z => mid (20+e) 0 z (rotation v k e z i) i = some (announced pkt i)

def KeyRead (db : Cache) (v : Version) (k e : ℕ) (h : List Input)
    (pkt : Data (Tuple (keyCount k)) 12 (10+e)) :=
  Read db h fun i z => mid (10+e) 1 z (switching v k e z i) i = some (announced pkt i)

theorem MainRead.jobs {pkt : Data (Tuple (count v k)) 17 (20+e)}
    (read : MainRead db v k e h pkt) (size : h.length = (HayateGkr.calls 17 (20+e)).length) :
    ∃ z, Provided (rotationPlan v k e) (parent z) 0 pkt.tasks := by
  obtain ⟨z,eq⟩ := initial (by rw [size];exact lookup_positive _ _) read
  exact ⟨z,((HayateLookupRead.decoded _ _ _ _ _ _ _ _ _ _).mp eq).2.1⟩

theorem KeyRead.jobs {pkt : Data (Tuple (keyCount k)) 12 (10+e)}
    (read : KeyRead db v k e h pkt) (size : h.length = (HayateGkr.calls 12 (10+e)).length) :
    ∃ z, Provided (switchingPlan v k e) (parent z) 1 pkt.tasks := by
  obtain ⟨z,eq⟩ := initial (by rw [size];exact lookup_positive _ _) read
  exact ⟨z,((HayateLookupRead.decoded _ _ _ _ _ _ _ _ _ _).mp eq).2.1⟩

theorem point (pkt : Data (Tuple r) (jobs lift) (depth lift e))
    (le : f.length = early lift k) (w : World) (pool : Pool (Tuple r)) (h l m : List Input) :
    List.ofFn (lookupPoint w pool pkt h l m) = full lift k e ((phases f h l m).map (page w)) := by
  rw [lookupPoint,HayatePointTape.data,full,HayatePointTape.point,phases,
    ← show (f.map (page w)).length = early lift k by rw [List.length_map,le]]
  simp only [List.map_append,List.drop_left]

theorem played_check {atOpening : Page → Prop} {stage : Stage d r bs} (t : Played w spec lift pkt h atOpening)
    (seen : atOpening z) (path : AtPoint pool stage g layout w pkt h l m)
    (sizes : Sizes f h l m d j n bs xs ys)
    (first : ∀ rest, a.check (a.play.run (f.map (page w) ++ rest)))
    (last : ∀ rest, c.check (c.play.run (l.map (page w) ++ rest))) :
    Equations spec lift (path.script a c) ((phases f h l m).map (page w)) z :=
  path.checked sizes first (fun rest => ⟨(t pool rest).1,(t pool rest).2 z seen⟩) last


open HayateStagePrefix (Format)
open HayateParcel (Parcel)
open HayateTableAliases (Compatible)
open HayateStageView (Ordered equal)
open HayateViewRows (rows entry)
open HayateProjectionGuard (Guard)
open HayateDeferredParser (readEntry)
open HayateReadRows (Plan)
open HayateStack (roundOuter)
open NativeRootMessage (Digest)

variable {ctx : Digest} {pg : Page}

theorem rotation_view {p : Plan (count v k)} {fmt : Format 18 (count v k) bs}
    (t : Parcel fmt) (pkt : Data (Tuple (count v k)) 17 (20+e)) (w : World)
    (le : f.length = early true k) (len : h.length = (HayateGkr.calls 17 (20+e)).length)
    (size : k ≤ 2^e) (small : k ≤ 1024) (middle : MainRead db v k e h pkt)
    (shape : HayateGeometry.Rotation v k p) (ok : Compatible p (rows t))
    (ord : Ordered p ctx true pg (HayateStageOrder.rotation v k (equal p)))
    (guard : Guard p v k e ctx true pg ((phases f h l m).map (page w)))
    (read : readEntry p ctx true k pg = some (entry t.sent.stage)) :
    ∃ path : AtPoint (HayateRebase.pool t.sent.stage) t.sent.stage (k*54) (roundOuter e)
      w pkt h l m, (∀ gate, HayateMapping.Main v gate path.registry) ∧
        t.located path.seen ∧ ∀ final, path.seen.addresses (t.found final).stage := by
  obtain ⟨_,first⟩ := middle.jobs len
  have same := point (lift := true) (e := e) pkt le w
    (HayateRebase.pool t.sent.stage) h l m
  obtain ⟨reg,order,data,all,seen,st,found,final⟩ :=
    HayateLookupView.rotation t pkt (lookupPoint w (HayateRebase.pool t.sent.stage) pkt h l m)
      same size first shape ok ord guard read
  exact ⟨⟨reg,order,data,by omega,seen,st,rfl⟩,all,found,final⟩

theorem switch_view {p : Plan (keyCount k)} {fmt : Format 11 (keyCount k) bs}
    (t : Parcel fmt) (pkt : Data (Tuple (keyCount k)) 12 (10+e)) (w : World)
    (le : f.length = early false k) (len : h.length = (HayateGkr.calls 12 (10+e)).length)
    (size : k ≤ 2^e) (small : k ≤ 1024) (middle : KeyRead db v k e h pkt)
    (shape : HayateGeometry.Switching k p) (ok : Compatible p (rows t))
    (ord : Ordered p ctx false pg (HayateStageOrder.switching v k (equal p)))
    (guard : Guard p v k e ctx false pg ((phases f h l m).map (page w)))
    (read : readEntry p ctx false k pg = some (entry t.sent.stage)) :
    ∃ path : AtPoint (HayateRebase.pool t.sent.stage) t.sent.stage (k*25)
      (HayateStack.switching e) w pkt h l m,
      (∀ gate : Fin k, HayateMapping.SwitchAt v gate path.registry) ∧
      t.located path.seen ∧ ∀ final, path.seen.addresses (t.found final).stage := by
  obtain ⟨_,first⟩ := middle.jobs len
  have same := point (lift := false) (e := e) pkt le w
    (HayateRebase.pool t.sent.stage) h l m
  obtain ⟨reg,order,data,all,seen,st,found,final⟩ :=
    HayateLookupView.switching t pkt (lookupPoint w (HayateRebase.pool t.sent.stage) pkt h l m)
      same size first shape ok ord guard read
  exact ⟨⟨reg,order,data,by omega,seen,st,rfl⟩,all,found,final⟩

theorem batch_exists (pos : 1 ≤ k) (size : k+1 ≤ 1024) :
    ∃ b : HayateNative.Batch, b.pred = k ∧ b.bits = Nat.clog 2 (k+1) := by
  have fit := Nat.le_pow_clog (by decide : 1 < 2) (k+1)
  have gt : 0 < Nat.clog 2 (k+1) := by
    by_contra! low
    rw [Nat.eq_zero_of_le_zero low,pow_zero] at fit
    omega
  have lt : 2^(Nat.clog 2 (k+1)-1) < k+1 := by
    by_contra! low
    have := Nat.clog_le_of_le_pow low
    omega
  exact ⟨⟨k,pos,size,_,fit,lt⟩,rfl,rfl⟩

/-- Both sides of a role use the pool at its received stage. The final
lookup test is required on the page at the start of this opening. -/
structure Established (w : World) (spec : Fin (j+1) → Spec s) (lift : Bool)
    (pkt : Data (Tuple r) j n) (atOpening : Page → Prop)
    (f h l m : List Input) (t : Stage d r bs)
    (v : Role r d g j n bs X Y xs ys) : Prop where
  sizes : Sizes f h l m d j n bs xs ys
  data : ∀ x, (v.registry x).data = pkt
  received : (v.received (v.play.run ((phases f h l m).map (page w)))).stage = t
  aligned :
    let out := v.play.run ((phases f h l m).map (page w))
    let stage := (v.received out).stage
    shift t stage = t ∧ v.early.linked out.x stage ∧ (v.late out.x out.out).linked out.y stage
  checked : ∀ z, atOpening z → Equations spec lift v ((phases f h l m).map (page w)) z

theorem AtPoint.established {atOpening : Page → Prop} {stage : Stage d r bs}
    (path : AtPoint pool stage g layout w pkt h l m)
    (sizes : Sizes f h l m d j n bs xs ys)
    (first : ∀ rest,
      let x := a.play.run (f.map (page w) ++ rest)
      a.check x ∧ a.linked x stage)
    (mid : Played w spec lift pkt h atOpening)
    (last : ∀ rest,
      let y := c.play.run (l.map (page w) ++ rest)
      c.check y ∧ c.linked y stage) :
    Established w spec lift pkt atOpening f h l m stage (path.script a c) := by
  refine ⟨sizes,fun x => path.jobs x,path.at_stage sizes,
    path.linked sizes (first _).2 (last _).2,?_⟩
  exact fun _ seen => played_check mid seen path sizes
    (fun rest => (first rest).1) (fun rest => (last rest).1)

theorem Sizes.suffix (sz : Sizes f h l m d j n bs xs ys)
    (v : Role r d g j n bs X Y xs ys) (w : World) :
    HayateCommitted.suffix v ((phases f h l m).map (page w)) = m.map (page w) := by
  rw [HayateCommitted.suffix,phases,← sz.early,← sz.lookup,← sz.late]
  simp only [List.map_append,← List.length_map (f := page w) (as := f),
    ← List.length_map (f := page w) (as := h),← List.length_map (f := page w) (as := l),
    List.drop_left]
end
end FormalProof4FHE.HasteBoots.HayateRustScript
