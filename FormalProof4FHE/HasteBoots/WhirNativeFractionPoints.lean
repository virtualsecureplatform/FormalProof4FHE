module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTree

@[expose] public section
/-! In-place interpolation of four child values and exact cancellation
of repeated Boolean coordinates in the registered sumcheck. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPoints
open WhirGoldFour (K two)
open WhirGateCubic (Vec bits cut Low)
open WhirGateSteps (Msg line)
open WhirGateMask (Cube point)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrRewind (Level halves)
open WhirNativeFractionTree (atRow Copies halvesCopies)
noncomputable section

variable {k : ℕ} {s : Setup} (z : Vec k) (i : Fin k)

def fixed (l j : ℕ) : Vec k :=
  fun p => if p.val < l then z p else if j.testBit (p.val-l) then 1 else 0

def suffix (j : ℕ) : Cube k := fun p => j.testBit (p.val-(i.val+1))

def active (t : Level s (k+1)) (r : Row s) (l j : ℕ) : Msg :=
  halves t r (fixed z l j)

theorem first (t : Level s (k+1)) (r : Row s) (j : ℕ) :
    active z t r 0 j = atRow t r j := by
  have h : fixed z 0 j = point (bits k j) := by funext p; simp [fixed,point,bits]; rfl
  simp only [active,h,halves,WhirGkrRewind.select]
  rfl

theorem last (t : Level s (k+1)) (r : Row s) :
    active z t r k 0 = halves t r z := by
  have h : fixed z k 0 = z := by funext p; exact ite_eq_left p.isLt
  rw [active,h]

theorem endpoint (j b : ℕ) (hb : b < 2) :
    cut z i (suffix i j) b = fixed z i.val (2*j+b) := by
  funext p
  by_cases h : p < i
  · simp only [cut,fixed,ite_eq_left h,ite_eq_left (show p.val < i.val from h)]
  rw [cut,ite_eq_right h,fixed,ite_eq_right (show ¬ p.val < i.val from h)]
  by_cases e : p = i
  · subst p
    rw [ite_eq_left rfl,Nat.sub_self,Nat.testBit_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
    interval_cases b <;> simp
  rw [ite_eq_right e,point,suffix,show p.val-i.val = p.val-(i.val+1)+1 by omega,
    ← Nat.testBit_div_two,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hb,add_zero]

theorem low (f : K → K) (h : Low 1 f) (x : K) : f x = f 0 + x*(f 1-f 0) := by
  obtain ⟨p,h,eq⟩ := h
  have val (y : K) : f y = p.coeff 0 + p.coeff 1 * y := by
    rw [← eq,p.eval_eq_sum_range' (show p.natDegree < 2 from Nat.lt_succ_of_le h)]
    simp [Finset.sum_range_succ]
  rw [val,val 0,val 1]
  ring

def interpolate (l h : Msg) (x : K) : Msg := fun j => l j + x*(h j - l j)

theorem interp (t : Level s (k+1)) (r : Row s) (j : ℕ) (x : K) :
    halves t r (cut z i (suffix i j) x) =
      interpolate (active z t r i.val (2*j)) (active z t r i.val (2*j+1)) x := by
  have lo := endpoint z i j 0 (by decide)
  have hi := endpoint z i j 1 (by decide)
  simp only [Nat.cast_zero,Nat.cast_one,add_zero] at lo hi
  funext u
  have lin : Low 1 (fun x => halves t r (cut z i (suffix i j) x) u) := by
    fin_cases u <;> exact WhirGkrRewind.linear _ _ _ _
  have h := low _ lin x
  simpa only [lo,hi,active,interpolate] using h

theorem advancePoint (j : ℕ) : fixed z (i.val+1) j = cut z i (suffix i j) (z i) := by
  funext p
  by_cases eq : p = i
  · subst p
    simp [fixed,cut]
  have le : p.val < i.val+1 ↔ p < i := by omega
  simp only [fixed,le,cut,ite_eq_right eq,point,suffix]
  rfl

theorem bind (t : Level s (k+1)) (r : Row s) (j : ℕ) :
    active z t r (i.val+1) j =
      interpolate (active z t r i.val (2*j)) (active z t r i.val (2*j+1)) (z i) := by
  rw [active,advancePoint,interp]

theorem topBit (z : Vec (k+1)) (t : Level s (k+1+1)) (copies : Copies t) (r : Row s)
    (i : Fin (k+1)) (last : i.val = k) (x : K) :
    halves t r (cut z i (suffix i 0) x) = active z t r i.val 0 := by
  apply halvesCopies _ copies
  intro p lt
  rw [cut,ite_eq_left (show p < i by omega),fixed,ite_eq_left (by omega)]

theorem lowBit (n j p : ℕ) (hp : p < n) :
    (2^n+j).testBit p = j.testBit p := by
  have h : (2^n + j) % 2^n = j % 2^n := Nat.add_mod_left _ _
  have e := congrArg (fun u => u.testBit p) h
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hp,Bool.true_and] using e

theorem duplicate (z : Vec (k+1)) (t : Level s (k+1+1)) (copies : Copies t) (r : Row s)
    (i : Fin (k+1)) (j : ℕ) (x : K) :
    halves t r (cut z i (suffix i (2^(k-(i.val+1))+j)) x) =
    halves t r (cut z i (suffix i j) x) := by
  apply halvesCopies _ copies
  intro p lt
  by_cases h : p < i
  · simp [cut,h]
  by_cases e : p = i
  · simp [cut,e]
  simp only [cut,ite_eq_right h,ite_eq_right e,point,suffix,lowBit _ _ _ (by omega :
    p.val-(i.val+1) < k-(i.val+1))]
  rfl

theorem blocks (f : ℕ → K) (d w : ℕ) :
    ∑ j ∈ Finset.range (d*w), f j =
      ∑ j ∈ Finset.range d, ∑ l ∈ Finset.range w, f (j*w+l) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]

theorem cutBlock (j l : ℕ) (lt : l < 2^(i.val+1)) (x : K) :
    cut z i (bits k (j*2^(i.val+1)+l)) x = cut z i (suffix i j) x := by
  funext p
  by_cases h : p < i
  · simp only [cut,ite_eq_left h]
  by_cases e : p = i
  · simp only [cut,ite_eq_right h,ite_eq_left e]
  have shift : ((j*2^(i.val+1)+l) >>> (i.val+1)) = j := by
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm j,Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt lt,add_zero]
  have bit := congrArg (fun t : ℕ => t.testBit (p.val-(i.val+1))) shift
  simp only [Nat.testBit_shiftRight,show i.val+1+(p.val-(i.val+1)) = p.val by omega] at bit
  simp only [cut,ite_eq_right h,ite_eq_right e,point,bits,suffix,bit]
  rfl

theorem lineSum (f : Vec k → K) (x : K) :
    line f z i x = 2^(i.val+1) *
      ∑ j ∈ Finset.range (2^(k-(i.val+1))), f (cut z i (suffix i j) x) := by
  have cover : Function.Bijective (fun j : Fin (2^k) => bits k j.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun u v eq => Fin.ext (WhirGateCubic.inject _ _ u.isLt v.isLt eq),by simp [Cube]⟩
  have size : 2^k = 2^(k-(i.val+1)) * 2^(i.val+1) := by
    rw [← pow_add,show k-(i.val+1)+(i.val+1) = k by omega]
  rw [line,← Equiv.sum_comp (Equiv.ofBijective _ cover)]
  change ∑ j : Fin (2^k), f (cut z i (bits k j.val) x) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => f (cut z i (bits k j) x)),size,blocks,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _ ∈ Finset.range (2^(i.val+1)), f (cut z i (suffix i j) x) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [cutBlock z i j l (Finset.mem_range.mp hl)]
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPoints
