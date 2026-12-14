module
public import FormalProof4FHE.HasteBoots.WhirStageReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirStageOffsets
open WhirStageWire (Shape Book Part Present Missing Batch Registration)
open WhirLiftSource (Rep original)
open WhirStageAllocation (Allocated)
open WhirStageReader (Spec)
open WhirStageWeights (usable)
open WhirGoldFour (K)
open NativeTranscript InputIndexedOracle
open Finset
noncomputable section

variable {n p r t : ℕ}

def prior (f : Fin n → ℕ) (i : Fin n) := ∑ j ∈ Iio i, f j

theorem bound (f : Fin n → ℕ) (i : Fin n) : prior f i + f i ≤ ∑ j, f j := by
  rw [prior,add_comm,← sum_insert (show i ∉ Iio i by simp)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem ordered (f : Fin n → ℕ) (i j : Fin n) (lt : i < j) :
    prior f i + f i ≤ prior f j := by
  rw [prior,add_comm,← sum_insert (show i ∉ Iio i by simp),prior]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro k hk
  rw [mem_Iio]
  rcases mem_insert.mp hk with rfl | h
  · exact lt
  · exact (mem_Iio.mp h).trans lt

variable (sh : Shape) (start : ℕ)

abbrev Stage (sh : Shape) := Fin sh.stages.val
abbrev Table (sh : Shape) (i : Stage sh) := Fin (sh.tables i).val
abbrev Query (sh : Shape) (i : Stage sh) := Fin (sh.queries i).val
abbrev Vector (sh : Shape) := Fin sh.missing.val

def tableSize (i : Stage sh) (j : Table sh i) :=
  (sh.queries i).val * (sh.cells i j).val
def stageSize (i : Stage sh) := ∑ j, tableSize sh i j
def vectorSize (i : Vector sh) := (sh.counts i).val * 4

def rowStart (i : Stage sh) (j : Table sh i) (q : Query sh i) :=
  start + prior (stageSize sh) i + prior (tableSize sh i) j + q.val * (sh.cells i j).val

def crossBase := start + ∑ i, stageSize sh i
def crossStart (i : Vector sh) (j : Fin (sh.counts i).val) :=
  crossBase sh start + prior (vectorSize sh) i + j.val * 4
def maskStart := crossBase sh start + ∑ i, vectorSize sh i

theorem rowEnd (i : Stage sh) (j : Table sh i) (q : Query sh i) :
    rowStart sh start i j q + (sh.cells i j).val ≤ crossBase sh start := by
  have x := bound (stageSize sh) i
  have y : prior (tableSize sh i) j + tableSize sh i j ≤ stageSize sh i :=
    bound (tableSize sh i) j
  have z := Nat.mul_le_mul_right (sh.cells i j).val q.isLt
  rw [Nat.succ_mul] at z
  change prior (tableSize sh i) j + (sh.queries i).val * (sh.cells i j).val ≤ stageSize sh i at y
  apply le_trans _ (Nat.add_le_add_left x start)
  unfold rowStart
  omega

theorem crossEnd (i : Vector sh) (j : Fin (sh.counts i).val) :
    crossStart sh start i j + 4 ≤ maskStart sh start := by
  have x := bound (vectorSize sh) i
  have y := Nat.mul_le_mul_right 4 j.isLt
  rw [Nat.succ_mul] at y
  apply le_trans _ (Nat.add_le_add_left x (crossBase sh start))
  unfold crossStart
  rw [show vectorSize sh i = (sh.counts i).val * 4 from rfl]
  omega

variable {sh} {i : Stage sh}

theorem earlierQuery (j : Table sh i) (q q' : Query sh i) (lt : q < q') :
    rowStart sh start i j q + (sh.cells i j).val ≤ rowStart sh start i j q' := by
  have h := Nat.mul_le_mul_right (sh.cells i j).val (show q.val + 1 ≤ q'.val from lt)
  rw [Nat.succ_mul] at h
  unfold rowStart
  omega

theorem earlierTable (j j' : Table sh i) (lt : j < j') (q q' : Query sh i) :
    rowStart sh start i j q + (sh.cells i j).val ≤ rowStart sh start i j' q' := by
  have h := ordered (tableSize sh i) _ _ lt
  rw [show tableSize sh i j = (sh.queries i).val * (sh.cells i j).val from rfl] at h
  have y := Nat.mul_le_mul_right (sh.cells i j).val q.isLt
  rw [Nat.succ_mul] at y
  unfold rowStart
  omega

theorem earlierStage (i' : Stage sh) (lt : i < i') (j : Table sh i) (j' : Table sh i')
    (q : Query sh i) (q' : Query sh i') :
    rowStart sh start i j q + (sh.cells i j).val ≤ rowStart sh start i' j' q' := by
  have h := ordered (stageSize sh) _ _ lt
  have x : prior (tableSize sh i) j + tableSize sh i j ≤ stageSize sh i :=
    bound (tableSize sh i) j
  rw [show tableSize sh i j = (sh.queries i).val * (sh.cells i j).val from rfl] at x
  have y := Nat.mul_le_mul_right (sh.cells i j).val q.isLt
  rw [Nat.succ_mul] at y
  unfold rowStart
  omega

theorem earlierVector (v w : Vector sh) (lt : v < w) (j : Fin (sh.counts v).val)
    (j' : Fin (sh.counts w).val) :
    crossStart sh start v j + 4 ≤ crossStart sh start w j' := by
  have h := ordered (vectorSize sh) _ _ lt
  rw [show vectorSize sh v = (sh.counts v).val * 4 from rfl] at h
  unfold crossStart
  omega

theorem earlierCell (v : Vector sh) (j j' : Fin (sh.counts v).val) (lt : j < j') :
    crossStart sh start v j + 4 ≤ crossStart sh start v j' := by
  unfold crossStart
  omega

def present (ref : Present sh p i) : Present sh p i :=
  { ref with off := rowStart sh start i ref.table }

def missing (ref : Missing sh) : Missing sh :=
  { ref with off := crossStart sh start ref.vector ref.row }

def part (a : Part sh p r i) : Part sh p r i :=
  { a with route := fun j => (a.route j).map (present start) (missing start) }

def book (bk : Book sh p r t) : Book sh p r t :=
  { bk with parts := fun j => part start (bk.parts j) }

theorem allocated (a : Part sh p r i) (j : Fin r) (cap : maskStart sh start + 4 ≤ usable) :
    Allocated (part start a) j := by
  dsimp only [Allocated,part]
  cases h : a.route j with
  | inl ref =>
    intro q
    change rowStart sh start i ref.table q + (sh.cells i ref.table).val ≤ usable
    apply (rowEnd sh start i ref.table q).trans
    unfold maskStart at cap
    omega
  | inr ref =>
    exact (crossEnd sh start ref.vector ref.row).trans (show maskStart sh start ≤ usable by omega)

def reader (bk : Book sh p r t) (j : Fin (t+1)) (plain : (bk.parts j).transpose = id)
    (cap : maskStart sh start + 4 ≤ usable) (head middle : ℕ)
    (gamma : Input → K) (base : Input → Batch r t) : Spec p r :=
  ⟨sh,t,book start bk,j,plain,fun _ _ => allocated start _ _ cap,
    maskStart sh start,cap,head,middle,gamma,base⟩

variable {s : WhirLookupRegistration.Setup} {l : ℕ}
    {c : WhirGkrLayout.Chain s n l} {d : WhirGkrTerminal.Data s}

/-- The public row routing fixes the table and physical row number.
All reader and registration addresses are derived from the same cursor. -/
structure Routing (c : WhirGkrLayout.Chain s n l) (d : WhirGkrTerminal.Data s)
    (part : Part sh d.shape.extra r i) where
  depth : ℕ
  fits : depth ≤ d.shape.vars
  width : 2^((original c d).toList.take depth).length * (4+d.shape.extra) ≤ 2^18
  count : Rep d → ℕ
  layout : ∀ rep, MatrixFold.Cube ((original c d).toList.drop depth).length →
    Option (Fin (count rep))
  row : ∀ rep, Fin (count rep) → Fin r
  query : Rep d → Fin (sh.queries i).val
  low : ∀ rep, (part.query (query rep)).xs = (original c d).toList.take depth
  table : Rep d → Table sh i
  size : ∀ rep, count rep * (4+d.shape.extra) ≤ (sh.cells i (table rep)).val
  route : ∀ rep j, ∃ ref, part.route (row rep j) = .inl ref ∧ ref.table = table rep ∧ ref.row = j.val

variable (a : Part sh d.shape.extra r i) (rt : Routing c d a)

def registration (cap : maskStart sh start + 4 ≤ usable) : Registration c d (part start a) where
  depth := rt.depth
  fits := rt.fits
  width := rt.width
  count := rt.count
  layout := rt.layout
  row := rt.row
  query := rt.query
  low := rt.low
  off rep := rowStart sh start i (rt.table rep) (rt.query rep)
  cap rep := by
    have h := rowEnd sh start i (rt.table rep) (rt.query rep)
    have le := rt.size rep
    unfold maskStart at cap
    omega
  ref rep j := present start (rt.route rep j).choose
  route rep j := by
    exact congrArg (Sum.map (present start) (missing start)) (rt.route rep j).choose_spec.1
  number rep j := (rt.route rep j).choose_spec.2.2
  address rep j := by
    exact congrArg (fun j => rowStart sh start i j (rt.query rep)) (rt.route rep j).choose_spec.2.1

open WhirStageWire (rows crosses claim terms)
open WhirStageReader (read)
open WhirStageAcceptance (Pads)

def Inside (sh : Shape) (ts : WhirOtp.Terms) :=
  ∀ e ∈ ts, start ≤ e.1 ∧ e.1 < maskStart sh start

theorem insideJoined {xs : Fin n → WhirOtp.Terms} (h : ∀ j, Inside start sh (xs j)) :
    Inside start sh (WhirOtp.joined xs) := by
  intro e he
  obtain ⟨ys,hy,mem⟩ := List.mem_flatten.mp he
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  exact h j e mem

theorem inside (a : Part sh p r i) (j : Fin r)
    (v : (rows sh).Val) (x : (crosses sh).Val) (gamma : K) :
    Inside start sh (claim (part start a) v x gamma j).terms := by
  dsimp only [claim,part]
  cases h : a.route j with
  | inl ref =>
    apply insideJoined
    intro e
    let idx := (WhirStageRows.index (WhirStageWire.stage (part start a) v)).symm e
    have base := rowEnd sh start i ref.table idx.1
    have width := ref.fits
    rw [Nat.succ_mul] at width
    have lane : idx.2.val < 4+p := idx.2.isLt
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    let off := rowStart sh start i ref.table idx.1 + ref.row * (4+p) + idx.2.val
    change start ≤ off ∧ off < maskStart sh start
    have first : start ≤ rowStart sh start i ref.table idx.1 := by unfold rowStart; omega
    unfold maskStart
    dsimp only [off]
    omega
  | inr ref =>
    intro e he
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp he
    have endAt := crossEnd sh start ref.vector ref.row
    let off := crossStart sh start ref.vector ref.row + l.val
    change start ≤ off ∧ off < maskStart sh start
    have first : start ≤ crossStart sh start ref.vector ref.row := by
      unfold crossStart crossBase
      omega
    dsimp only [off]
    omega

theorem pads (bk : Book sh p r t) (j : Fin (t+1)) (plain : (bk.parts j).transpose = id)
    (cap : maskStart sh start + 4 ≤ usable) (head middle : ℕ)
    (gamma : Input → K) (base : Input → Batch r t) (pr : NativeRootMessage.Digest)
    (pre : Input) (mem : WhirOtp.Memory)
    (same : ∀ i, start ≤ i → i < maskStart sh start + 4 → (base pre).mem i = mem i) :
    Pads (read (reader start bk j plain cap head middle gamma base) pr pre) mem := by
  apply WhirStageAcceptance.support
  intro off hit
  rcases hit with ⟨k,rfl⟩ | ⟨i,l,v,h,_⟩
  · change (base pre).mem (maskStart sh start + k.val) = _
    apply same
    · unfold maskStart crossBase
      omega
    · omega
  · simp only [terms,i.isLt,↓reduceDIte] at h
    let cfg := reader start bk j plain cap head middle gamma base
    let vals := WhirStageWire.decode (rows sh) (pre.take (WhirStageReader.gpSize cfg))
    let cross := WhirStageWire.decode (crosses sh) (pre.take (WhirStageReader.bpSize cfg pr))
    have b := inside start (bk.parts l) i vals cross (gamma pre) (off,v) h
    exact same _ b.1 (b.2.trans_le (Nat.le_add_right _ _))

def branch (bk : Book sh d.shape.extra r t) (j : Fin (t+1))
    (plain : (bk.parts j).transpose = id) (cap : maskStart sh start + 4 ≤ usable)
    (head middle : ℕ) (gamma : Input → K) (base : Input → Batch r t)
    (route : Routing c d (bk.parts j))
    (msg : WhirStageReader.Message (reader start bk j plain cap head middle gamma base)) :
    WhirStageReader.Branch c d (reader start bk j plain cap head middle gamma base) :=
  ⟨registration start (bk.parts j) route cap,msg⟩

theorem address (cap : maskStart sh start + 4 ≤ usable) (rep : Rep d)
    (j : Fin (rt.count rep)) (lane : WhirPulled.Lane d.shape.extra)
    (v : (rows sh).Val) :
    (WhirStageWire.record v ((registration start a rt cap).ref rep j) (rt.query rep)).address lane =
      rowStart sh start i (rt.table rep) (rt.query rep) + j.val * (4+d.shape.extra) + lane.val := by
  let reg := registration start a rt cap
  change (reg.ref rep j).off (reg.query rep) + (reg.ref rep j).row * (4+d.shape.extra) + lane.val = _
  exact congrArg₂ (fun x y : ℕ => x + y * (4+d.shape.extra) + lane.val)
    (reg.address rep j) (reg.number rep j)

/-- Checked advancement of the verifier's auxiliary cursor. The bound
on the usable region also rules out overflow at each successful step. -/
def advance : List ℕ → ℕ → Option ℕ
  | [], cursor => some cursor
  | len :: rest, cursor =>
    if cursor + len ≤ usable then advance rest (cursor + len) else none

theorem advanced (ls : List ℕ) (init : ℕ) (valid : init ≤ usable) (stop : ℕ) :
    advance ls init = some stop ↔ init + ls.sum ≤ usable ∧ stop = init + ls.sum := by
  induction ls generalizing init with
  | nil => simp [advance,valid,eq_comm]
  | cons len ls ih =>
    rw [advance,List.sum_cons,← Nat.add_assoc]
    split
    · exact ih _ (by assumption)
    · simp only [reduceCtorEq, false_iff]
      omega

def lengths {n : ℕ} (blocks : Fin n → List ℕ) := (List.ofFn blocks).flatten

theorem sumLengths {n : ℕ} (blocks : Fin n → List ℕ) :
    (lengths blocks).sum = ∑ i, (blocks i).sum := by
  rw [lengths,List.sum_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

def requests (sh : Shape) :=
  lengths (fun i : Stage sh => lengths fun j : Table sh i =>
    List.replicate (sh.queries i).val (sh.cells i j).val) ++
  lengths (fun v : Vector sh => List.replicate (sh.counts v).val 4) ++ [4]

theorem cursor (sh : Shape) (init : ℕ) :
    init + (requests sh).sum = maskStart sh init + 4 := by
  simp only [requests,List.sum_append,sumLengths,List.sum_replicate,nsmul_eq_mul,List.sum_cons,
    List.sum_nil,Nat.add_zero,maskStart,crossBase,stageSize,tableSize,vectorSize,Nat.add_assoc]
  rfl

theorem initial {ls : List ℕ} {init stop : ℕ} (ne : ls ≠ [])
    (h : advance ls init = some stop) : init ≤ usable := by
  cases ls with
  | nil => contradiction
  | cons len ls =>
    rw [advance] at h
    split at h
    · omega
    · contradiction

theorem success (sh : Shape) (init stop : ℕ) :
    advance (requests sh) init = some stop ↔
      maskStart sh init + 4 ≤ usable ∧ stop = maskStart sh init + 4 := by
  by_cases valid : init ≤ usable
  · rw [advanced _ _ valid,cursor]
  · constructor
    · intro h
      exact False.elim (valid (initial (by simp [requests]) h))
    · rintro ⟨cap,_⟩
      unfold maskStart crossBase at cap
      omega

theorem noOverflow (ls : List ℕ) (init stop : ℕ) (valid : init ≤ usable)
    (ok : advance ls init = some stop) : init + ls.sum < 2^64 := by
  have h := ((advanced _ _ valid _).mp ok).1
  exact h.trans_lt (by rw [(WhirStageWeights.layout 0).1]; decide)

end
end FormalProof4FHE.HasteBoots.WhirStageOffsets
