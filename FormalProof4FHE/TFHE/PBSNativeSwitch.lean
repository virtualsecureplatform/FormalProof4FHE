module

public import FormalProof4FHE.TFHE.PBSMachineWords

@[expose] public section

/-!
# A bit-vector key switch

The switched part processes each suffix coordinate and its rows in
TFHEpp order. Each low coefficient is updated with 16-bit addition
or subtraction, and a zero digit performs no table access. The proof
identifies the resulting words with the integer program.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native

variable {p : Params}

theorem cast_mod (bits : ℕ) (x : ℤ) :
    BitVec.ofInt bits (x % 2^bits) = BitVec.ofInt bits x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]

theorem cast_sub (bits : ℕ) (x y : ℤ) :
    BitVec.ofInt bits (x-y) = BitVec.ofInt bits x - BitVec.ofInt bits y := by
  rw [sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

def addRow (x : LowWord) (d : ℤ) (row : ℕ → LowWord) : LowWord :=
  if 0 < d then x - row (d.toNat-1)
  else if d < 0 then x + row ((-d).toNat-1)
  else x

theorem addRow_eq (x d : ℤ) (row : ℕ → ℤ) :
    addRow (BitVec.ofInt 16 x) d (fun j => BitVec.ofInt 16 (row j)) =
      BitVec.ofInt 16 (x - digitSign d * row (slot d)) := by
  unfold addRow digitSign slot
  rcases lt_trichotomy d 0 with hd|rfl|hd
  · have he : d.natAbs = (-d).toNat := by omega
    simp [hd, not_lt.mpr hd.le, he, BitVec.ofInt_add]
  · simp
  · have he : d.natAbs = d.toNat := by omega
    simp [hd, not_lt.mpr hd.le, hd.ne', he, cast_sub]

abbrev LowVector (p : Params) := Option (Fin p.n) → LowWord

def initial (s : SwitchData p) : LowVector p
  | none => narrow (BitVec.ofInt 32 s.body)
  | some i => if hi : i.val < copied p then narrow (BitVec.ofInt 32 (s.prefixMask ⟨i.val,hi⟩))
    else 0

theorem initial_eq (s : SwitchData p) (hp : p.lowBits = 16) (k : Option (Fin p.n)) :
    initial s k = BitVec.ofInt 16 (lowInput s k) := by
  cases k with
  | none => rw [initial,lowInput,hp,narrow_eq]
  | some i =>
    rw [initial,lowInput,hp]
    split
    · rw [narrow_eq]
    · rfl

def updateOne (x : High) (rows : SwitchTable p) (k : Option (Fin p.n))
    (prev : LowWord) (j : Fin p.ksRows) : LowWord :=
  addRow prev (getDigit p.ksBits x j) (fun m => BitVec.ofInt 16 (rows j.rev m k))

def contribution (x : ℤ) (rows : SwitchTable p) (k : Option (Fin p.n)) (j : Fin p.ksRows) : ℤ :=
  let d := ksDigit p x j
  digitSign d * rows j (slot d) k

theorem fold_rows (x : ℤ) (rows : SwitchTable p) (k : Option (Fin p.n))
    (hw : p.ksBits < 32) (ht : p.ksRows*p.ksBits ≤ 32) (l : List (Fin p.ksRows)) (v : ℤ) :
    l.foldl (updateOne (BitVec.ofInt 32 x) rows k) (BitVec.ofInt 16 v) =
      BitVec.ofInt 16 (v - (l.map (fun j => contribution x rows k j.rev)).sum) := by
  induction l generalizing v with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons,updateOne,getDigit_eq x hw ht,addRow_eq,ih,
      List.map_cons,List.sum_cons,sub_add_eq_sub_sub]
    rfl

def switchOne (prev : LowVector p) (x : High) (rows : SwitchTable p) : LowVector p :=
  fun k => (List.finRange p.ksRows).foldl (updateOne x rows k) (prev k)

theorem switchOne_eq (prev : Low p) (x : ℤ) (rows : SwitchTable p)
    (hw : p.ksBits < 32) (ht : p.ksRows*p.ksBits ≤ 32) (k : Option (Fin p.n)) :
    switchOne (fun i => BitVec.ofInt 16 (prev i)) (BitVec.ofInt 32 x) rows k =
      BitVec.ofInt 16 (switchUpdate prev x rows k) := by
  rw [switchOne,fold_rows x rows k hw ht,← List.ofFn_eq_map,List.sum_ofFn]
  have h := Equiv.sum_comp (Fin.revPerm (n := p.ksRows)) (contribution x rows k)
  simp only [Fin.revPerm_apply] at h
  rw [h]
  rfl

variable (s : Setup p) (center : ℤ) (x : Errors p)

def switching : ℕ → LowVector p :=
  states (initial (s.input center x)) (fun i old =>
    switchOne old (BitVec.ofInt 32 (s.suffixMask i)) (s.rows x i))

theorem switching_eq (hp : valid p = true) (hl : p.lowBits = 16) (j : ℕ) :
    switching s center x j = fun k => BitVec.ofInt 16 (s.switchedState center x j k) := by
  unfold valid at hp
  obtain ⟨_,_,_,hb,_,_,hw,ht,_⟩ := of_decide_eq_true hp
  unfold switching Setup.switchedState
  induction j with
  | zero => exact funext (initial_eq _ hl)
  | succ j ih =>
    rw [states,states,ih]
    split
    · funext k
      rw [hl,cast_mod,switchOne_eq _ _ _ hw (ht.trans hb)]
    · rfl

def switchedWords : LowVector p := switching s center x (switched p)

theorem switched_eq (hp : valid p = true) (hl : p.lowBits = 16) (hn : 0 < switched p)
    (k : Option (Fin p.n)) :
    ((switchedWords s center x k).toNat:ℤ) = addressWords (s.address center x) k := by
  rw [switchedWords,switching_eq s center x hp hl,unsigned]
  have h : addressWords (s.address center x) k = s.switchedState center x (switched p) k :=
    by cases k <;> rfl
  rw [h]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hj,Setup.switchedState,states,dite_eq_left (by omega : j < switched p),hl,Int.emod_emod]

end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Native
