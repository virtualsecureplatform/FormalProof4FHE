module
public import FormalProof4FHE.TFHE.PBSMergeStock
@[expose] public section
/-! The linear action of translations of existing key-switch masks.
No ciphertext is modified and no additional randomness is used. -/
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

abbrev Z := Fin 65536
abbrev Vector := RoundIdx → Z
abbrev Direction := Suffix → Fin stock.ksRows → Fin (halfStep stock.ksBits) → Z

def key (s : Setup stock) (W : SwitchMasks) : Setup stock :=
  {s with switchMask := fun i r j k =>
    if h : j < halfStep stock.ksBits then (W i r ⟨j,h⟩ k).val else 0}

def move (d : Direction) (u : Vector) : SwitchMasks :=
  fun i r j k => d i r j * u k

def coeff (ct : Cipher) (d : Direction) : Z :=
  -∑ i : Suffix, ∑ r : Fin stock.ksRows,
    let z := ksDigit stock (ct (some (rear i))).toNat r
    (digitSign z : Z) * (if h : slot z < halfStep stock.ksBits then d i r ⟨slot z,h⟩ else 0)

variable (s : Setup stock) (x : Errors stock) (ct : Cipher) (W : SwitchMasks)

def changeAt (u : Vector) : Option RoundIdx → Z
  | some k => u k
  | none => ∑ k, (selector (s.key k):Z) * u k

theorem wrap (a : ℤ) : ((a % 2^stock.lowBits : ℤ) : Z) = (a : Z) := by
  apply Fin.ext
  rw [Fin.val_intCast,Fin.val_intCast,show stock.lowBits = 16 by rfl]
  norm_num

theorem mask_delta (d : Direction) (u : Vector) (i : Suffix)
    (r : Fin stock.ksRows) (j : ℕ) (k : RoundIdx) :
    ((key s (W + move d u)).switchMask i r j k : Z) =
      ((key s W).switchMask i r j k : Z) +
        (if h : j < halfStep stock.ksBits then d i r ⟨j,h⟩ else 0) * u k := by
  simp only [key,Pi.add_apply,move]
  split
  · have hv (z : TorusWord stock.lowBits) : ((z.val : ℤ) : Z) = z := by
      change ((z.val : ℤ) : Fin 65536) = (z : Fin 65536)
      apply Fin.ext
      rw [Fin.val_intCast,Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.isLt),Int.toNat_natCast]
    rw [hv,hv]
    rfl
  · simp

theorem row_delta (d : Direction) (u : Vector) (i : Suffix)
    (r : Fin stock.ksRows) (j : ℕ) (k : Option RoundIdx) :
    ((key s (W + move d u)).rows x i r j k : Z) =
      ((key s W).rows x i r j k : Z) +
        (if h : j < halfStep stock.ksBits then d i r ⟨j,h⟩ else 0) * changeAt s u k := by
  cases k with
  | some k => exact mask_delta s W d u i r j k
  | none =>
    simp only [Setup.rows, wrap, Int.cast_add,Int.cast_sum,Int.cast_mul,mask_delta,
      changeAt,Finset.mul_sum]
    simp only [key,mul_add,Finset.sum_add_distrib,add_assoc]
    split <;> simp only [mul_left_comm (d _ _ _) _ _,zero_mul,mul_zero]

def loaded := loadCipher (key s W) admissible ct

def addr := (loaded s ct W).address (Native.phase s ct) x

theorem unfolded (k : Option RoundIdx) :
    (addressWords (addr s x ct W) k : Z) =
      (lowInput ((loaded s ct W).input (Native.phase s ct) x) k : Z) -
      ∑ i : Suffix, ∑ r : Fin stock.ksRows,
        let z := ksDigit stock (ct (some (rear i))).toNat r
        (digitSign z : Z) * ((key s W).rows x i r (slot z) k : Z) := by
  have h : addressWords (addr s x ct W) k =
      (loaded s ct W).switchedState (Native.phase s ct) x (switched stock) k := by cases k <;> rfl
  rw [h]
  let f (i : Suffix) := ∑ r : Fin stock.ksRows,
    let z := ksDigit stock (ct (some (rear i))).toNat r
    (digitSign z : Z) * ((key s W).rows x i r (slot z) k : Z)
  suffices ∀ n, n ≤ switched stock →
      ((loaded s ct W).switchedState (Native.phase s ct) x n k : Z) =
        (lowInput ((loaded s ct W).input (Native.phase s ct) x) k : Z) -
        ∑ j ∈ Finset.range n, if hj : j < switched stock then f ⟨j,hj⟩ else 0 by
    simpa only [← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left] using this _ le_rfl
  intro n
  induction n with
  | zero => simp [Setup.switchedState,states]
  | succ n ih =>
    intro hn
    have hlt : n < switched stock := hn
    unfold Setup.switchedState at *
    rw [states,dite_eq_left hlt,switchUpdate,wrap,Int.cast_sub,ih hlt.le,
      Finset.sum_range_succ,dite_eq_left hlt,sub_add_eq_sub_sub]
    simp only [Int.cast_sum,Int.cast_mul]
    rfl

theorem delta (d : Direction) (u : Vector) (k : Option RoundIdx) :
    (addressWords (addr s x ct (W + move d u)) k : Z) =
    (addressWords (addr s x ct W) k : Z) + coeff ct d * changeAt s u k := by
  rw [unfolded,unfolded]
  simp only [coeff,row_delta,mul_add,Finset.sum_add_distrib,neg_mul,Finset.sum_mul,mul_assoc]
  rw [sub_add_eq_sub_sub,← sub_eq_add_neg]
  rfl


def mask : Vector := fun i => ((addr s x ct W).mask i : Z)

theorem mask_move (d : Direction) (u : Vector) (h : coeff ct d = 1) :
    mask s x ct (W + move d u) = mask s x ct W + u := by
  funext i
  have he := delta s x ct W d u (some i)
  rw [h,one_mul] at he
  exact he

theorem addr_val (k : Option RoundIdx) :
    (((addressWords (addr s x ct W) k : Z).val):ℤ) = addressWords (addr s x ct W) k := by
  have h := switched_eq (loaded s ct W) (Native.phase s ct) x admissible rfl
    (by decide +kernel) k
  unfold addr
  rw [← h,Fin.val_intCast]
  generalize switchedWords _ _ _ k = v
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt),Int.toNat_natCast]

theorem unchanged (d : Direction) (u : Vector) (h : coeff ct d = 0) :
    addr s x ct (W + move d u) = addr s x ct W := by
  have he (k : Option RoundIdx) : addressWords (addr s x ct (W + move d u)) k =
      addressWords (addr s x ct W) k := by
    rw [← addr_val s x ct (W + move d u),delta,h,zero_mul,add_zero,addr_val]
  have hm : (addr s x ct (W + move d u)).mask = (addr s x ct W).mask :=
    funext fun i => he (some i)
  have hb : (addr s x ct (W + move d u)).body = (addr s x ct W).body := he none
  exact congrArg₂ (fun m b => AddressData.mk m s.key b) hm hb

variable (t : Twiddles) (r : RowWords)

def nand (l y : Cipher) := evaluate t .nand (prepare t (key s W) r) l y

theorem nand_eq (l y : Cipher) :
    let c := Native.combine .nand l y
    nand s W t r l y = extractCipher (Native.accumulator (t.library stock)
      (loaded s c W) (Native.phase s c) (keyErrors r) positive) := by
  intro c
  rw [nand,evaluate_eq]
  exact process_eq _ (key s W) admissible c (center := Native.phase s c) (Int.ModEq.refl _) (x := keyErrors r) rfl _

theorem stable (d : Direction) (u : Vector) (l y : Cipher)
    (h : coeff (Native.combine .nand l y) d = 0) :
    nand s (W + move d u) t r l y = nand s W t r l y := by
  let c := Native.combine .nand l y
  have hv : switchedWords (loaded s c (W + move d u)) (Native.phase s c) (keyErrors r) =
      switchedWords (loaded s c W) (Native.phase s c) (keyErrors r) := by
    funext k
    apply BitVec.eq_of_toNat_eq
    apply Int.ofNat_injective
    exact (switched_eq (loaded s c (W + move d u)) _ _ admissible rfl (by decide +kernel) k).trans
      ((congrArg (fun a => addressWords a k) (unchanged s (keyErrors r) c W d u h)).trans
        (switched_eq (loaded s c W) _ _ admissible rfl (by decide +kernel) k).symm)
  rw [nand_eq,nand_eq]
  dsimp only [Native.accumulator]
  rw [hv]
  rfl
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
