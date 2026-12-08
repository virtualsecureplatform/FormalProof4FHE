namespace HasteBootsExtractedStatement
open Aeneas Aeneas.Std Result

/-- Record the stage counters at each successful test of the Rust loop guard.
Fuel exhaustion at an active stage is an error, so success includes the final
false guard after the last update. -/
def scalarStages (n : Std.Usize) : ℕ → Std.Usize → Std.Usize → Std.Usize →
    Result (List (ℕ × ℕ × ℕ))
  | fuel, t, m, w => do
    if ← statement.scalar_active m n then
      match fuel with
      | 0 => fail .panic
      | k+1 =>
        let (nextT,nextM,nextW) ← statement.scalar_advance t m w
        let later ← scalarStages n k nextT nextM nextW
        ok ((t.val,m.val,w.val)::later)
    else ok []

def stageGeometry : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, groups => (2^k,groups,groups) :: stageGeometry k (groups*2)

/-- After j stages the next chunk has two halves of length 2^r, and
the twiddle slice starts at the number of chunks. -/
theorem stage_at (j r groups : ℕ) :
    (stageGeometry (r+1+j) groups)[j]? =
      some (2^r,groups*2^j,groups*2^j) := by
  induction j generalizing groups with
  | zero => simp [stageGeometry]
  | succ j ih =>
    rw [Nat.add_succ,stageGeometry,List.getElem?_cons_succ,ih]
    simp only [pow_succ]
    ring_nf

/-- At each stage every slot belongs to one chunk, one operand and one
lane. The indexed twiddle lies inside the original N-word table. -/
theorem stage_pair_address (groups half chunk lane : ℕ) (chunkFits : chunk < groups)
    (laneFits : lane < half) :
    let left := chunk*(2*half)+lane
    let right := left+half
    left / (2*half) = chunk ∧ right / (2*half) = chunk ∧
    left % (2*half) = lane ∧ right % (2*half) = lane+half ∧
    right < groups*(2*half) ∧ groups+chunk < groups*(2*half) := by
  dsimp only
  have positive : 0 < 2*half := by omega
  have one := Nat.mul_le_mul_right (2*half) chunkFits
  have two := Nat.mul_le_mul_left groups (show 2 ≤ 2*half by omega)
  rw [Nat.succ_mul,Nat.mul_comm chunk (2*half)] at one
  rw [Nat.add_assoc (chunk*(2*half)) lane half]
  rw [Nat.mul_comm chunk (2*half)]
  simp only [Nat.mul_add_div positive, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (show lane < 2*half by omega),Nat.mod_eq_of_lt (show lane+half < 2*half by omega),
    Nat.div_eq_of_lt (show lane < 2*half by omega),Nat.div_eq_of_lt (show lane+half < 2*half by omega)]
  simp only [Nat.add_zero, true_and]
  constructor <;> omega

private theorem scalar_stages_loop (n : Std.Usize) (k : ℕ) (t m w : Std.Usize)
    (groups : 0 < m.val) (width : n.val = m.val * 2^k)
    (half : t.val = 2^k / 2) (offset : w.val = m.val) :
    scalarStages n k t m w = ok (stageGeometry k m.val) := by
  induction k generalizing t m w with
  | zero =>
    have stop : ¬ m < n := by change ¬ m.val < n.val; simp_all
    simp [scalarStages,statement.scalar_active,stop,stageGeometry]
  | succ k ih =>
    have scale : 0 < 2^k := Nat.two_pow_pos _
    have factor : n.val = m.val*2*(2^k) := by rw [width,pow_succ]; ring
    have doubled : m.val*2 ≤ n.val := by
      rw [factor]
      exact Nat.le_mul_of_pos_right _ scale
    have maxN := n.hmax
    have active : m < n := by change m.val < n.val; omega
    obtain ⟨t',div,divVal⟩ := UScalar.div_spec t (y := 2#usize) (by scalar_tac)
    obtain ⟨m',mul,mVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := m) (y := 2#usize) (by scalar_tac))
    obtain ⟨w',wmul,wVal⟩ := WP.spec_imp_exists (Usize.mul_spec (x := w) (y := 2#usize) (by scalar_tac))
    change m'.val = m.val*2 at mVal
    change w'.val = w.val*2 at wVal
    change t'.val = t.val/2 at divVal
    have tVal : t.val = 2^k := by rw [half,pow_succ]; omega
    have tail := ih t' m' w' (by omega) (by rw [mVal]; exact factor)
      (by rw [divVal,tVal]) (by omega)
    simp [scalarStages,statement.scalar_active,active,statement.scalar_advance,div,mul,wmul,
      tail,stageGeometry,tVal,mVal,offset]

theorem calibrated_start (n : Std.Usize) (fits : n.val ≤ 1024) :
    ∃ t, statement.scalar_start n = ok (true,t,1#usize,1#usize) ∧ t.val = n.val / 2 := by
  obtain ⟨t,div,val⟩ := UScalar.div_spec n (y := 2#usize) (by scalar_tac)
  have test : n ≤ statement.RECURSION_THRESHOLD := by
    unfold statement.RECURSION_THRESHOLD
    change n.val ≤ 1024
    exact fits
  refine ⟨t,?_,val⟩
  simp only [statement.scalar_start,div,bind_tc_ok]
  have sh : (1#usize <<< 0#usize) = ok (1#usize) := by
    obtain ⟨x,run,_,bits⟩ := WP.spec_imp_exists
      (Usize.ShiftLeft_spec (1#usize) (0#usize) (by
        change 0 < System.Platform.numBits
        rcases System.Platform.numBits_eq with eqn | eqn <;> omega))
    have zero : (0#usize).val = 0 := by scalar_tac
    have eqn : x = 1#usize := by
      apply UScalar.eq_of_val_eq
      change x.bv.toNat = (1#usize).bv.toNat
      rw [bits,zero,BitVec.shiftLeft_zero]
    exact eqn ▸ run
  have mul : (0#usize * 1#usize) = ok (0#usize) := by
    obtain ⟨x,run,val⟩ := WP.spec_imp_exists
      (Usize.mul_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have eqn : x = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact eqn ▸ run
  have add : (1#usize + 0#usize) = ok (1#usize) := by
    obtain ⟨x,run,val⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := 1#usize) (y := 0#usize) (by scalar_tac))
    have eqn : x = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
    exact eqn ▸ run
  simp only [sh,mul,add,bind_tc_ok,decide_eq_true test]

/-- Every calibrated scalar transform takes the breadth-first branch and
runs its exact number of stages. -/
theorem calibrated_scalar_stages (n : Std.Usize) (h : ℕ) (size : n.val = 2^h)
    (fits : n.val ≤ 1024) :
    ∃ t m w, statement.scalar_start n = ok (true,t,m,w) ∧
      scalarStages n h t m w = ok (stageGeometry h 1) := by
  obtain ⟨t,start,val⟩ := calibrated_start n fits
  refine ⟨t,1#usize,1#usize,start,?_⟩
  apply scalar_stages_loop n h t (1#usize) (1#usize) (by scalar_tac)
  · simpa using size
  · rw [val,size]
  · rfl


/-- Splitting an exact scalar chunk yields a zip with one pair per lane.
Returning the two updated borrows places both words at their original offsets. -/
theorem scalar_split_zip {T : Type} (chunk : Slice T) (t : Std.Usize)
    (size : chunk.length = 2*t.val) :
    ∃ (lo hi : Slice T) (back : Slice T × Slice T → Slice T),
      core.slice.Slice.split_at_mut chunk t = ok ((lo,hi),back) ∧
      (lo.val.zip hi.val).length = t.val ∧
      (∀ i, i < t.val → (lo.val.zip hi.val)[i]? =
        (chunk.val[i]?).bind (fun a => (chunk.val[t.val+i]?).map (fun b => (a,b)))) ∧
      ∀ (left right : Slice T), left.length = t.val → right.length = t.val →
        (back (left,right)).length = chunk.length ∧
        ∀ i, i < t.val → (back (left,right)).val[i]? = left.val[i]? ∧
          (back (left,right)).val[t.val+i]? = right.val[i]? := by
  have bound : t ≤ chunk.length := by omega
  obtain ⟨⟨⟨lo,hi⟩,back⟩,run,hlen,hrlen,low,high,restore⟩ :=
    WP.spec_imp_exists (core.slice.Slice.split_at_mut.spec chunk t bound)
  refine ⟨lo,hi,back,run,?_,?_,?_⟩
  · change lo.val.length = t.val at hlen
    change hi.val.length = chunk.length-t.val at hrlen
    rw [List.length_zip,hlen,hrlen,size]
    omega
  · intro i inside
    have hc : chunk.val.length = 2*t.val := size
    have hl : lo.val.length = t.val := hlen
    have hh : hi.val.length = chunk.length-t.val := hrlen
    rw [List.getElem?_eq_getElem (by rw [List.length_zip,hl,hh,size]; omega),
      List.getElem_zip, List.getElem?_eq_getElem (by omega : i < chunk.val.length),
      List.getElem?_eq_getElem (by omega : t.val+i < chunk.val.length)]
    change lo.val = chunk.val.take t.val at low
    change hi.val = chunk.val.drop t.val at high
    simp [low,high]
  · intro left right leftLen rightLen
    obtain ⟨joined,len⟩ := restore left right leftLen (by omega)
    refine ⟨len,?_⟩
    intro i inside
    change left.val.length = t.val at leftLen
    rw [joined,List.getElem?_append_left (by omega : i < left.val.length),
      List.getElem?_append_right (by omega : left.val.length ≤ t.val+i)]
    simp [leftLen]

end HasteBootsExtractedStatement
