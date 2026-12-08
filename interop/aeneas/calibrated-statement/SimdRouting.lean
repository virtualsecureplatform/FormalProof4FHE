namespace HasteBootsExtractedStatement

/-- A packed stage reads the two sides of the same butterfly, selects its
chunk's twiddle, and restores every address by repeating the interleave. -/
private def packedRoute (lanes half : Nat) (operands weights : List Nat) : Prop :=
  operands.length = (2*lanes) ∧ weights.length = lanes ∧
  (∀ i : Fin lanes,
    let left := operands[i.val]?.getD (2*lanes)
    let right := operands[lanes+i.val]?.getD (2*lanes)
    let group := weights[i.val]?.getD lanes
    left % (2*half) < half ∧ right = left+half ∧ left/(2*half) = group ∧ group < lanes/half) ∧
  ∀ i : Fin (2*lanes), operands[operands[i.val]?.getD (2*lanes)]? = some i.val

/-- The selector tables used by the pinned AVX-512 final three stages. -/
theorem packed_v4_routes :
    packedRoute 8 1 operandRoute1 weightRoute1 ∧
    packedRoute 8 2 operandRoute2 weightRoute2 ∧
    packedRoute 8 4 operandRoute4 weightRoute4 := by
  unfold packedRoute
  decide +kernel

/-- Both packed AVX2 stages pair the correct operands and undo their shuffles. -/
theorem packed_v3_routes :
    packedRoute 4 1 avx2OperandRoute1 avx2WeightRoute1 ∧
    packedRoute 4 2 avx2OperandRoute2 avx2WeightRoute2 := by
  unfold packedRoute
  decide +kernel


open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots.NativeFields (goldilocksModulus)

inductive PackedStage where
  | avx2Half1 | avx2Half2 | avx512Half1 | avx512Half2 | avx512Half4

def PackedStage.layout : PackedStage → Nat × Nat × List Nat × List Nat
  | .avx2Half1 => (4,1,avx2OperandRoute1,avx2WeightRoute1)
  | .avx2Half2 => (4,2,avx2OperandRoute2,avx2WeightRoute2)
  | .avx512Half1 => (8,1,operandRoute1,weightRoute1)
  | .avx512Half2 => (8,2,operandRoute2,weightRoute2)
  | .avx512Half4 => (8,4,operandRoute4,weightRoute4)

open PackedStage (layout)

/-- Read one output after input interleave, butterfly and output interleave. -/
def packedOutput (stage : PackedStage) (data weight : Nat → Std.U64) (index : Nat) : Result Std.U64 := do
  let (lanes,_,operands,weights) := layout stage
  let slot := operands[index]?.getD (2*lanes)
  let lane := slot % lanes
  let a := data (operands[lane]?.getD (2*lanes))
  let b := data (operands[lanes+lane]?.getD (2*lanes))
  let w := weight (weights[lane]?.getD lanes)
  let pair ← if lanes = 4 then statement.lane_butterfly4 a b w else statement.lane_butterfly8 a b w
  ok (if slot < lanes then pair.1 else pair.2)

private theorem output_addresses (stage : PackedStage) :
    let (lanes,half,operands,weights) := layout stage
    ∀ j : Fin (2*lanes),
      let slot := operands[j.val]?.getD (2*lanes)
      let lane := slot % lanes
      let group := j.val/(2*half)
      let first := group*(2*half)+j.val%half
      operands[lane]?.getD (2*lanes) = first ∧
      operands[lanes+lane]?.getD (2*lanes) = first+half ∧
      weights[lane]?.getD lanes = group ∧ (slot < lanes ↔ j.val%(2*half) < half) := by
  cases stage <;> decide +kernel

/-- Each physical output of every packed stage equals the corresponding
word of the scalar butterfly at its natural addresses. -/
theorem packed_output_exact (stage : PackedStage) (data weight : Nat → Std.U64)
    (canonical : ∀ i, (data i).val < goldilocksModulus) :
    let (lanes,half,_,_) := layout stage
    ∀ j : Fin (2*lanes),
      let group := j.val/(2*half)
      let first := group*(2*half)+j.val%half
      ∃ pair, statement.solinas_butterfly (data first) (data (first+half)) (weight group) = ok pair ∧
        packedOutput stage data weight j.val =
          ok (if j.val%(2*half) < half then pair.1 else pair.2) := by
  generalize shape : layout stage = desc
  obtain ⟨lanes,half,operands,weights⟩ := desc
  intro j group first
  have addr := output_addresses stage
  rw [shape] at addr
  obtain ⟨left,right,twiddle,side⟩ := addr j
  obtain ⟨p,m,scalar,pv,mv⟩ := solinas_butterfly_exact (data first) (data (first+half))
    (weight group) (canonical first)
  obtain ⟨x,y,four,eight,xv,yv⟩ := simd_lane_butterfly_exact (data first) (data (first+half))
    (weight group) (canonical first)
  have ex : x = p := UScalar.eq_of_val_eq (xv.trans pv.symm)
  have ey : y = m := UScalar.eq_of_val_eq (yv.trans mv.symm)
  subst x
  subst y
  refine ⟨(p,m),scalar,?_⟩
  unfold packedOutput
  rw [shape]
  dsimp only
  change _ = first at left
  change _ = first+half at right
  change _ = group at twiddle
  rw [left,right,twiddle]
  by_cases width : lanes = 4
  · rw [ite_eq_left width,four,bind_tc_ok]
    simp only [side]
  · rw [ite_eq_right width,eight,bind_tc_ok]
    simp only [side]


/-- Use the native packed-array widths to locate the block and its twiddles. -/
def packedStageOutput (stage : PackedStage) (data weight : Nat → Std.U64) (start j : Nat) :=
  let lanes := (layout stage).1
  let half := (layout stage).2.1
  let block := j / (2*lanes)
  packedOutput stage (fun i => data (block*(2*lanes)+i))
    (fun i => weight (start+block*(lanes/half)+i)) (j%(2*lanes))

/-- A packed callback depends only on words inside its mutable block and
the associated immutable twiddle group. Prior writes elsewhere are immaterial. -/
theorem packed_output_local (stage : PackedStage) (data other weight twid : Nat → Std.U64)
    (j : Fin (2*(layout stage).1))
    (same : ∀ i < 2*(layout stage).1, data i = other i)
    (weights : ∀ i < (layout stage).1/(layout stage).2.1, weight i = twid i) :
    packedOutput stage data weight j.val = packedOutput stage other twid j.val := by
  have bounds : ∀ idx : Fin (2*(layout stage).1),
      let (lanes,_,ops,ws) := layout stage
      let lane := (ops[idx.val]?.getD (2*lanes)) % lanes
      ops[lane]?.getD (2*lanes) < 2*lanes ∧
      ops[lanes+lane]?.getD (2*lanes) < 2*lanes ∧
      ws[lane]?.getD lanes < lanes/(layout stage).2.1 := by
    cases stage <;> decide +kernel
  cases stage <;> obtain ⟨a,b,w⟩ := bounds j <;>
    simp only [packedOutput,layout] at * <;> rw [same _ a,same _ b,weights _ w]

/-- The local packed computation at any global index uses the scalar stage's
operand pair, twiddle and choice of sum or difference. -/
theorem packed_stage_word (stage : PackedStage) (data weight : Nat → Std.U64)
    (canonical : ∀ i, (data i).val < goldilocksModulus) (start j : Nat) :
    let half := (layout stage).2.1
    let group := j/(2*half)
    let first := group*(2*half)+j%half
    ∃ pair, statement.solinas_butterfly (data first) (data (first+half)) (weight (start+group)) = ok pair ∧
      packedStageOutput stage data weight start j =
        ok (if j%(2*half) < half then pair.1 else pair.2) := by
  let lanes := (layout stage).1
  let half := (layout stage).2.1
  let block := j/(2*lanes)
  let localIdx := j%(2*lanes)
  let g := localIdx/(2*half)
  let a := g*(2*half)+localIdx%half
  have pos : 0 < 2*lanes := by cases stage <;> decide
  have idx : localIdx < 2*lanes := Nat.mod_lt _ pos
  have run := packed_output_exact stage (fun i => data (block*(2*lanes)+i))
    (fun i => weight (start+block*(lanes/half)+i)) (fun i => canonical _)
  change ∀ i : Fin (2*lanes), _ at run
  obtain ⟨pair,scalar,output⟩ := run ⟨localIdx,idx⟩
  have addresses : block*(2*lanes)+a = j/(2*half)*(2*half)+j%half ∧
      block*(lanes/half)+g = j/(2*half) ∧
      (localIdx%(2*half) < half ↔ j%(2*half) < half) := by
    cases stage <;> simp only [a,g,localIdx,block,half,lanes,layout] <;> omega
  obtain ⟨operand,twiddle,side⟩ := addresses
  change statement.solinas_butterfly (data (block*(2*lanes)+a)) (data (block*(2*lanes)+(a+half)))
    (weight (start+block*(lanes/half)+g)) = ok pair at scalar
  simp only [← Nat.add_assoc (block*(2*lanes)) a half,operand,Nat.add_assoc start (block*(lanes/half)) g,twiddle] at scalar
  refine ⟨pair,scalar,?_⟩
  change packedStageOutput stage data weight start j =
    ok (if localIdx%(2*half) < half then pair.1 else pair.2) at output
  simpa only [side] using output


/-- Both pinned array-splitting helpers return a first slice whose element
count is the quotient, for every nonzero grouping width. -/
theorem pulp_array_counts (n width : Std.Usize) (positive : width.val ≠ 0) :
    ∃ count, statement.array_count n width = ok count ∧
      statement.array_count_mut n width = ok count ∧ count.val = n.val/width.val := by
  obtain ⟨count,run,val⟩ := UScalar.div_spec n (y := width) positive
  exact ⟨count,run,run,val⟩

/-- At a top-level packed stage with a complete buffer and an equally long
twiddle table, the zipped ranges visit every block. Each physical position
has a unique visited block and in-block offset. -/
theorem packed_zip_coverage (stage : PackedStage) (blocks : Nat) :
    let lanes := (layout stage).1
    let half := (layout stage).2.1
    let width := 2*lanes
    let n := blocks*width
    let start := n/(2*half)
    let dataCount := n/lanes/2
    let weightCount := (n-start)/(lanes/half)
    let visits := (List.range dataCount).zip (List.range weightCount)
    visits.length = blocks ∧
      (∀ k : Fin blocks, visits[k.val]? = some (k.val,k.val)) ∧
      ∀ j : Fin n, ∃! addr : Nat × Nat,
        addr.1 < visits.length ∧ addr.2 < width ∧ j.val = addr.1*width+addr.2 := by
  intro lanes half width n start dataCount weightCount visits
  have counts : dataCount = blocks ∧ blocks ≤ weightCount := by
    cases stage <;> simp only [dataCount,weightCount,start,n,width,lanes,half,layout] <;> omega
  have len : visits.length = blocks := by
    simp only [visits,List.length_zip,List.length_range,counts.1,Nat.min_eq_left counts.2]
  refine ⟨len,?_,?_⟩
  · intro k
    rw [List.getElem?_eq_getElem (by rw [len]; exact k.isLt)]
    simp [visits,List.getElem_zip]
  · intro j
    have inside := j.isLt
    have facts : j.val/width < blocks ∧ j.val%width < width ∧
        j.val = j.val/width*width+j.val%width := by
      cases stage <;> simp only [n,width,lanes,layout] at inside ⊢ <;> omega
    refine ⟨(j.val/width,j.val%width),⟨len ▸ facts.1,facts.2⟩,?_⟩
    rintro ⟨b,i⟩ ⟨_,hi,eqn⟩
    change i < width at hi
    change j.val = b*width+i at eqn
    apply Prod.ext <;> cases stage <;> simp only [width,lanes,layout] at hi eqn ⊢ <;> omega


/-- On the native stage geometry, the wide loop runs exactly while a
half-chunk contains at least one complete vector. -/
theorem wide_stage_guards (m n : Std.Usize) (h : Nat) (positive : 0 < m.val)
    (size : n.val = m.val * (2*2^h)) :
    statement.wide_active4 m n = ok (decide (2 ≤ h)) ∧
    statement.wide_active8 m n = ok (decide (3 ≤ h)) := by
  have limit (k : Nat) (hk : k ≤ h) : m.val * (2*2^k) ≤ n.val := by
    rw [size]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  have four : m.val < n.val/4 ↔ 2 ≤ h := by
    constructor
    · intro active
      by_contra small
      have bound : h ≤ 1 := by omega
      interval_cases h <;> simp_all
      omega
    · intro wide
      have := limit 2 wide
      omega
  have eight : m.val < n.val/8 ↔ 3 ≤ h := by
    constructor
    · intro active
      by_contra small
      have bound : h ≤ 2 := by omega
      interval_cases h <;> simp_all <;> omega
    · intro wide
      have := limit 3 wide
      omega
  obtain ⟨d4,r4,v4⟩ := UScalar.div_spec n (y := 4#usize) (by scalar_tac)
  obtain ⟨d8,r8,v8⟩ := UScalar.div_spec n (y := 8#usize) (by scalar_tac)
  change d4.val = n.val/4 at v4
  change d8.val = n.val/8 at v8
  simpa [statement.wide_active4,statement.wide_active8,r4,r8,v4,v8] using And.intro four eight

/-- Zipping the complete vectors from the two matching halves pairs exactly
one vector and lane for every butterfly in that chunk. -/
theorem wide_vector_coverage (lanes vectors : Nat) (positive : 0 < lanes) :
    let half := vectors*lanes
    let visits := (List.range (half/lanes)).zip (List.range (half/lanes))
    visits.length = vectors ∧ (∀ v : Fin vectors, visits[v.val]? = some (v.val,v.val)) ∧
      ∀ i : Fin half, i.val/lanes < visits.length ∧ i.val%lanes < lanes ∧
        i.val/lanes*lanes+i.val%lanes = i.val := by
  intro half visits
  have count : half/lanes = vectors := Nat.mul_div_cancel _ positive
  have len : visits.length = vectors := by simp [visits,count]
  refine ⟨len,?_,?_⟩
  · intro v
    rw [List.getElem?_eq_getElem (by rw [len]; exact v.isLt)]
    simp [visits,List.getElem_zip]
  · intro i
    rw [len]
    exact ⟨(Nat.div_lt_iff_lt_mul positive).2 i.isLt,Nat.mod_lt _ positive,Nat.div_add_mod' _ _⟩


private def wideActive (eight : Bool) (m n : Std.Usize) :=
  if eight then statement.wide_active8 m n else statement.wide_active4 m n

/-- Counter execution stops at the first false wide-loop guard. -/
def wideExit (eight : Bool) (n : Std.Usize) :
    Nat → Std.Usize → Std.Usize → Std.Usize → Result (Std.Usize × Std.Usize × Std.Usize)
  | 0,t,m,w => do
    let active ← wideActive eight m n
    if active then fail .panic else ok (t,m,w)
  | k+1,t,m,w => do
    let active ← wideActive eight m n
    if active then
      let (t',m',w') ← statement.scalar_advance t m w
      wideExit eight n k t' m' w'
    else ok (t,m,w)

private theorem wideGuard (eight : Bool) (n m : Std.Usize) (k : Nat)
    (size : n.val = m.val*2^k*(if eight then 8 else 4)) : wideActive eight m n
      = ok (decide (m.val < m.val*2^k)) := by
    let lanes : Nat := if eight then 8 else 4
    have lp : 0 < lanes := by cases eight <;> decide
    have quot : n.val/lanes = m.val*2^k := by change n.val = m.val*2^k*lanes at size; rw [size,Nat.mul_div_cancel _ lp]
    cases eight with
    | false =>
      obtain ⟨d,run,val⟩ := UScalar.div_spec n (y := 4#usize) (by scalar_tac)
      change d.val = n.val/4 at val
      change n.val/4 = _ at quot
      simp [wideActive,statement.wide_active4,run,val,quot]
    | true =>
      obtain ⟨d,run,val⟩ := UScalar.div_spec n (y := 8#usize) (by scalar_tac)
      change d.val = n.val/8 at val
      change n.val/8 = _ at quot
      simp [wideActive,statement.wide_active8,run,val,quot]

/-- From any valid top-level wide-loop state, the actual guards and checked
updates deliver the first packed half-width, group count and twiddle offset. -/
theorem wide_exit_exact (eight : Bool) (n : Std.Usize) (k : Nat) (t m w : Std.Usize)
    (positive : 0 < m.val) (offset : w.val = m.val) :
    let lanes : Nat := if eight then 8 else 4
    n.val = m.val*2^k*lanes → t.val = 2^k*(lanes/2) →
    ∃ t' m' w', wideExit eight n k t m w = ok (t',m',w') ∧
      t'.val = lanes/2 ∧ m'.val = m.val*2^k ∧ w'.val = m.val*2^k := by
  intro lanes size half
  have lp : 0 < lanes := by cases eight <;> decide
  induction k generalizing t m w with
  | zero =>
    refine ⟨t,m,w,?_,?_,by simp,by simpa using offset⟩
    · simp [wideExit,wideGuard eight n m _ size]
    · simpa using half
  | succ k ih =>
    have power := Nat.two_pow_pos k
    have factor : m.val*2^(k+1) = m.val*2*2^k := by rw [pow_succ]; ring
    have bound : m.val*2 ≤ n.val := by
      rw [size,factor]
      exact (Nat.le_mul_of_pos_right _ power).trans (Nat.le_mul_of_pos_right _ lp)
    have maxN := n.hmax
    have active : m.val < m.val*2^(k+1) := by
      rw [factor]
      have := Nat.le_mul_of_pos_right (m.val*2) power
      omega
    obtain ⟨t',div,tv⟩ := UScalar.div_spec t (y := 2#usize) (by scalar_tac)
    obtain ⟨m',mul,mv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := m) (y := 2#usize) (by scalar_tac))
    obtain ⟨w',wmul,wv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := w) (y := 2#usize) (by scalar_tac))
    change m'.val = m.val*2 at mv
    change w'.val = w.val*2 at wv
    change t'.val = t.val/2 at tv
    have nextSize : n.val = m'.val*2^k*lanes := by rw [size,factor,mv]
    have nextHalf : t'.val = 2^k*(lanes/2) := by
      rw [tv,half,pow_succ, Nat.mul_right_comm (2^k) 2 (lanes/2), Nat.mul_div_cancel _ (by decide)]
    obtain ⟨te,me,we,run,ht,hm,hw⟩ := ih t' m' w' (by omega) (by omega) nextSize nextHalf
    refine ⟨te,me,we,?_,ht,by rw [hm,mv,factor],by rw [hw,mv,factor]⟩
    simp [wideExit,wideGuard eight n m _ size,active,statement.scalar_advance,div,mul,wmul,run]


/-- Under the unsigned lane semantics of the individual instructions, the
two native widening helpers compute both words of the exact 128-bit product. -/
theorem intrinsic_wide_exact (a b : Std.U64) :
    intrinsicWide4 a.val b.val = (a.val*b.val%2^64,a.val*b.val/2^64) ∧
    intrinsicWide8 a.val b.val = (a.val*b.val%2^64,a.val*b.val/2^64) := by
  suffices h : intrinsicWide4 a.val b.val = _ by exact ⟨h,h⟩
  let base := 2^32
  let al := a.val%base
  let ah := a.val/base
  let bl := b.val%base
  let bh := b.val/base
  have ab := a.bv.isLt
  have bb := b.bv.isLt
  change a.val < 2^64 at ab
  change b.val < 2^64 at bb
  have parts (x : Nat) (hx : x < 2^64) :
      (x%base*base+x/base)%base = x/base := by dsimp [base]; omega
  have product : a.val*b.val = al*bl + (al*bh+ah*bl)*base + ah*bh*(base*base) := by
    calc
      _ = (al+ah*base)*(bl+bh*base) := by
        congr 1 <;> dsimp [al,ah,bl,bh,base] <;> omega
      _ = _ := by ring
  have limbMax (x y : Nat) (hx : x < base) (hy : y < base) :
      x*y ≤ 18446744065119617025 :=
    Nat.mul_le_mul (show x ≤ 4294967295 by dsimp [base] at hx; omega)
      (show y ≤ 4294967295 by dsimp [base] at hy; omega)
  have small (x : Nat) (hx : x < 2^64) : x%base < base ∧ x/base < base := by dsimp [base]; omega
  have ⟨alB,ahB⟩ := small a.val ab
  have ⟨blB,bhB⟩ := small b.val bb
  have ll := limbMax al bl alB blB
  have lh := limbMax al bh alB bhB
  have hl := limbMax ah bl ahB blB
  have hh := limbMax ah bh ahB bhB
  unfold intrinsicWide4
  dsimp only
  rw [parts _ ab,parts _ bb]
  simp only [show 4294967295 = 2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  change (( ((al*bh+ah*bl)%2^64*base%2^64)+al*bl)%2^64, _) = _
  rw [product]
  dsimp only [al,ah,bl,bh,base] at *
  apply Prod.ext <;> dsimp only <;> omega


/-- Connect the instruction-level results to the widening primitive used
in the checked SIMD transform. -/
theorem intrinsic_wide_matches_lane (a b : Std.U64) :
    ∃ lo hi, statement.lane4.widening_mul_u64x4 a b = ok (lo,hi) ∧
      intrinsicWide4 a.val b.val = (lo.val,hi.val) ∧
      intrinsicWide8 a.val b.val = (lo.val,hi.val) := by
  have ab := a.bv.isLt
  have bb := b.bv.isLt
  change a.val < 2^64 at ab
  change b.val < 2^64 at bb
  have bound := Nat.mul_le_mul (Nat.le_pred_of_lt ab) (Nat.le_pred_of_lt bb)
  obtain ⟨wide,mul,val⟩ := WP.spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 a) (y := UScalar.cast .U128 b) (by
      rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq,U128.max_eq]; exact bound.trans (by decide +kernel)))
  rw [U64.cast_U128_val_eq,U64.cast_U128_val_eq] at val
  obtain ⟨upper,shr,hval,_⟩ := WP.spec_imp_exists
    (U128.ShiftRight_IScalar_spec wide (64#i32) (by scalar_tac) (by scalar_tac))
  change upper.val = wide.val >>> 64 at hval
  rw [Nat.shiftRight_eq_div_pow] at hval
  have wb := wide.bv.isLt
  change wide.val < 2^128 at wb
  have same : (a.val*b.val%2^64,a.val*b.val/2^64) =
      ((UScalar.cast .U64 wide).val,(UScalar.cast .U64 upper).val) := by
    rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
    change _ = (wide.val%2^64,upper.val%2^64)
    rw [← val,hval,Nat.mod_eq_of_lt (by omega : wide.val/2^64 < 2^64)]
  obtain ⟨four,eight⟩ := intrinsic_wide_exact a b
  exact ⟨_,_,by simp only [statement.lane4.widening_mul_u64x4,lift,bind_tc_ok,mul,shr],
    four.trans same,eight.trans same⟩


/-- A signed compare produces all-one or all-zero bits in each 64-bit
lane. The sign bit of each mask byte controls the corresponding blend. -/
theorem avx2_compare_blend (a b yes no : Std.U64) :
    let gt := (b.bv ^^^ avx2CompareBias).slt (a.bv ^^^ avx2CompareBias)
    let mask : BitVec 64 := if gt then -1 else 0
    statement.lane4.cmp_gt_u64x4 a b = ok gt ∧
      ∃ selected, statement.lane4.select_u64x4 gt yes no = ok selected ∧
        ∀ i : Fin 8, selected.bv.extractLsb' (8*i.val) 8 =
          (if mask.getLsbD (8*i.val+7) then yes.bv else no.bv).extractLsb' (8*i.val) 8 := by
  intro gt mask
  have cmp (x y : BitVec 64) :
      decide (y < x) = (y ^^^ avx2CompareBias).slt (x ^^^ avx2CompareBias) := by
    have signed (z : BitVec 64) :
        (z ^^^ avx2CompareBias).toInt = (z.toNat : Int)-2^63 := by
      let v := (z ^^^ avx2CompareBias).toNat
      have upper : v/2^63 = z.toNat/2^63 ^^^ 1 := by
        dsimp only [v,BitVec.toNat_xor]
        exact Nat.xor_div_two_pow
      have lower : v%2^63 = z.toNat%2^63 := by
        dsimp only [v,BitVec.toNat_xor]
        rw [Nat.xor_mod_two_pow]
        change _ ^^^ 0 = _
        simp
      have bound := z.isLt
      have casesHigh : z.toNat/2^63 = 0 ∨ z.toNat/2^63 = 1 := by omega
      change (if 2*v < 2^64 then (v : Int) else (v : Int)-↑(2^64 : Nat)) = _
      rcases casesHigh with h | h <;> rw [h] at upper
      · change v/2^63 = 1 at upper
        split <;> omega
      · change v/2^63 = 0 at upper
        split <;> omega
    simp only [BitVec.slt,signed,BitVec.lt_def]
    have order : ((y.toNat : Int)-2^63 < (x.toNat : Int)-2^63) ↔ y.toNat < x.toNat := by omega
    simp only [order]
  constructor
  · change ok (decide (b.bv < a.bv)) = ok gt
    rw [cmp]
  · cases test : gt with
    | false =>
      refine ⟨no,rfl,?_⟩
      intro i
      simp [mask,test]
    | true =>
      refine ⟨yes,rfl,?_⟩
      intro i
      have signs : ∀ j : Fin 8, (-1 : BitVec 64).getLsbD (8*j.val+7) = true := by decide +kernel
      simp only [mask,test,ite_true,signs]


/-- Lane zero occupies the least significant bit of the AVX-512 mask. -/
private def packMask (test : Fin 8 → Bool) : BitVec 8 :=
  (BitVec.ofBoolListLE (List.ofFn test)).cast (List.length_ofFn)

private theorem packMask_bit (test : Fin 8 → Bool) (i : Fin 8) :
    (packMask test).getLsbD i.val = test i := by
  rw [packMask, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

private def blendMask (mask : BitVec 8) (no yes : Fin 8 → Std.U64) (i : Fin 8) :=
  if mask.getLsbD i.val then yes i else no i

/-- Both packed unsigned predicates select the same words as the lane model. -/
theorem avx512_compare_blend (a b yes no : Fin 8 → Std.U64) (i : Fin 8) :
    let gt := packMask (fun j => decide (a j > b j))
    let ge := packMask (fun j => decide (a j ≥ b j))
    statement.lane4.select_u64x4 (gt.getLsbD i.val) (yes i) (no i) = ok (blendMask gt no yes i) ∧
      blendMask gt no yes i = (if a i > b i then yes i else no i) ∧
      blendMask ge no yes i = (if a i ≥ b i then yes i else no i) := by
  intro gt ge
  simp only [statement.lane4.select_u64x4,blendMask,gt,ge,packMask_bit,decide_eq_true_eq]
  split <;> simp_all

/-- Combining the two comparison masks and blending the corrected sum
performs canonical carry reduction in all eight independent lanes. -/
theorem avx512_mask_reduction (low product : Fin 8 → Std.U64)
    (bound : ∀ i, (low i).val + (product i).val < 2*goldilocksModulus) :
    let p := statement.native_field.P
    let sum := fun i => core.num.U64.wrapping_add (low i) (product i)
    let carry := packMask (fun i => decide (product i > sum i))
    let below := packMask (fun i => decide (p > sum i))
    let selected := blendMask (~~~carry &&& below) (fun i => core.num.U64.wrapping_sub (sum i) p) sum
    ∀ i, statement.lane_finish8 (low i) (product i) = ok (selected i) ∧
      (selected i).val = ((low i).val + (product i).val) % goldilocksModulus := by
  intro p sum carry below selected i
  obtain ⟨out,_,run,val⟩ := simd_lane_finish_exact (low i) (product i) (bound i)
  have eqn : statement.lane_finish8 (low i) (product i) = ok (selected i) := by
    simp only [selected,blendMask,BitVec.getLsbD_and,BitVec.getLsbD_not,carry,below,
      packMask_bit,i.isLt,decide_true,Bool.true_and]
    change (if ((!decide (product i > sum i)) && decide (p > sum i)) then ok (sum i)
      else ok (core.num.U64.wrapping_sub (sum i) p)) = _
    split <;> simp_all
  exact ⟨eqn, (Result.ok.inj (eqn.symm.trans run)) ▸ val⟩


/-- Checked metadata for both raw views partitions the original slice. Every
prefix address has one array/lane coordinate and every suffix address has
one offset from the pointer passed to the second raw slice constructor. -/
theorem pulp_view_partition (n width : Std.Usize) (positive : width.val ≠ 0) :
    ∃ count mid rest, statement.array_view n width = ok (count,mid,rest) ∧
      statement.array_view_mut n width = ok (count,mid,rest) ∧
      count.val = n.val/width.val ∧ mid.val = count.val*width.val ∧
      rest.val = n.val%width.val ∧ mid.val+rest.val = n.val ∧
      (∀ j, j < mid.val → ∃! addr : Nat × Nat, addr.1 < count.val ∧
        addr.2 < width.val ∧ addr.1*width.val+addr.2 = j) ∧
      ∀ j, mid.val ≤ j → j < n.val → ∃! i, i < rest.val ∧ mid.val+i = j := by
  obtain ⟨count,div,cv⟩ := UScalar.div_spec n (y := width) positive
  have prefixBound : count.val*width.val ≤ n.val := cv ▸ Nat.div_mul_le_self _ _
  have maxN : n.val ≤ Usize.max := by scalar_tac
  obtain ⟨mid,mul,mv⟩ := WP.spec_imp_exists (Usize.mul_spec (x := count) (y := width)
    (prefixBound.trans maxN))
  obtain ⟨rest,sub,rv,_⟩ := WP.spec_imp_exists (UScalar.sub_spec (x := n) (y := mid) (by omega))
  have partition := Nat.div_add_mod' n.val width.val
  have rv' : rest.val = n.val%width.val := by rw [← cv,← mv] at partition; omega
  have total : mid.val+rest.val = n.val := by omega
  refine ⟨count,mid,rest,?_,?_,cv,mv,rv',total,?_,?_⟩
  · simp only [statement.array_view,div,mul,sub,bind_tc_ok]
  · simp only [statement.array_view_mut,div,mul,sub,bind_tc_ok]
  · intro j hj
    have pos : 0 < width.val := Nat.pos_of_ne_zero positive
    refine ⟨(j/width.val,j%width.val),⟨(Nat.div_lt_iff_lt_mul pos).2 (mv ▸ hj),
      Nat.mod_lt _ pos,Nat.div_add_mod' _ _⟩,?_⟩
    rintro ⟨q,i⟩ ⟨_,hi,eqn⟩
    change i < width.val at hi
    change q*width.val+i = j at eqn
    subst j
    rw [Nat.mul_comm q width.val,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_zero]
  · intro j after inside
    exact ⟨j-mid.val,⟨by omega,by omega⟩,fun i h => by omega⟩

/-- For a whole number of packed blocks the two native mutable views have
empty tails. Their composed address assigns each word a unique block,
side, and lane. -/
theorem packed_nested_views (n width : Std.Usize) (blocks : Nat)
    (positive : width.val ≠ 0) (size : n.val = (blocks*2)*width.val) :
    ∃ vectors mid tail pairs used last,
      statement.array_view_mut n width = ok (vectors,mid,tail) ∧
      statement.array_view_mut vectors (2#usize) = ok (pairs,used,last) ∧
      pairs.val = blocks ∧ tail.val = 0 ∧ last.val = 0 ∧
      ∀ j < n.val, ∃! addr : Nat × Nat × Nat,
        addr.1 < pairs.val ∧ addr.2.1 < 2 ∧ addr.2.2 < width.val ∧
        (addr.1*2+addr.2.1)*width.val+addr.2.2 = j := by
  obtain ⟨vectors,mid,tail,_,first,vc,mv,_,total,outer,_⟩ :=
    pulp_view_partition n width positive
  have pos := Nat.pos_of_ne_zero positive
  have nv : vectors.val = blocks*2 := by simpa [size, Nat.mul_div_cancel _ pos] using vc
  obtain ⟨pairs,used,last,_,second,pc,uc,lc,_,inner,_⟩ :=
    pulp_view_partition vectors (2#usize) (by scalar_tac)
  change pairs.val = vectors.val / 2 at pc
  change used.val = pairs.val * 2 at uc
  change last.val = vectors.val % 2 at lc
  have np : pairs.val = blocks := by omega
  have full : mid.val = n.val := by
    rw [mv,nv,size]
  refine ⟨vectors,mid,tail,pairs,used,last,first,second,np,by omega,by omega,?_⟩
  intro j hj
  obtain ⟨⟨v,l⟩,⟨hv,hl,hjv⟩,uniqueV⟩ := outer j (by omega)
  change v < vectors.val at hv
  obtain ⟨⟨b,s⟩,⟨hb,hs,hvb⟩,uniqueB⟩ := inner v (by omega)
  change b*2+s = v at hvb
  refine ⟨(b,s,l),⟨hb,hs,hl,by change (b*2+s)*width.val+l = j; rw [hvb]; exact hjv⟩,?_⟩
  rintro ⟨c,d,e⟩ ⟨hc,hd,he,eqn⟩
  change c < pairs.val at hc
  change d < 2 at hd
  have ve := uniqueV (c*2+d,e) ⟨by change c*2+d < vectors.val; omega,he,eqn⟩
  obtain ⟨cd,rfl⟩ := Prod.mk.inj ve
  have bs := uniqueB (c,d) ⟨hc,hd,cd⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj bs
  rfl

end HasteBootsExtractedStatement
