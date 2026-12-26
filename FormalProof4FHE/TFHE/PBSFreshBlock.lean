module

public import FormalProof4FHE.TFHE.PBSMaskGrid
public import FormalProof4FHE.TFHE.PBSFreshMask

@[expose] public section

/-! One step of stock blind rotation. The current accumulator and all
error words can be fixed before the new block of ring masks is drawn. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive

open Words Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators

noncomputable section

abbrev Block := Row stock → Index → Word
abbrev RingTape := RoundIdx → Block

def withRing (s : Setup stock) (R : RingTape) : Setup stock :=
  {s with ringMask := fun i b r j => (R i (b,r) j).val}

def blockAt (s : Setup stock) (x : Errors stock) (i : RoundIdx) (W : Block) : KeyBlock stock :=
  fun b r => encryptZero s.highKey (fun j => (W (b,r) j).val)
    (fun h => x (some (.inr (brNumber (p := stock) i b r h))))

def advance (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) :=
  cmuxStep (backend t s) a i old (blockAt s x i W)

def angle (a : AddressData stock) (i : RoundIdx) := nearest (a.mask i) (stock.lowBits-11)

def Live (a : AddressData stock) (i : RoundIdx) (old : Stored) : Prop :=
  ∃ z j, digits a i old z j ≠ 0

theorem diff_eq (a : AddressData stock) (i : RoundIdx) (old : Stored) (b : Bool) (j : Index) :
    difference a i old b j = shiftDiff (angle a i) (old b) j % 2^32 := by
  rw [difference, store, Pi.sub_apply, Pi.sub_apply, extend_at]
  rfl

theorem diff_trivial (a : AddressData stock) (i : RoundIdx) (old : Stored)
    (h : angle a i % 2048 = 0) : difference a i old = 0 := by
  funext b j
  rw [diff_eq, shiftDiff_apply, rot_period _ _ h, sub_self]
  simp

theorem zero_near (a : AddressData stock) (i : RoundIdx) (old : Stored)
    (h : ¬ Live a i old) : NearZero (difference a i old false) := by
  intro j
  let v := difference a i old false j
  have hz (r : Fin 3) : signedDigit 6 3 v r = 0 :=
    not_ne_iff.mp fun hn => h ⟨(false,r),j,hn⟩
  have he := signedDigit_sum 6 3 v
  simp only [hz, zero_mul, Finset.sum_const_zero] at he
  obtain ⟨k,hk⟩ := decomposition v 6 3 14
  change v - expandedWord v 6 3 = roundingError v 14 + 2^32*k at hk
  rw [← he, sub_zero] at hk
  refine ⟨roundingError v 14, ?_, ?_⟩
  · rw [abs_le]
    norm_num [roundingError, halfStep]
    omega
  · exact (Int.modEq_iff_add_fac.mpr ⟨k,hk⟩).symm

/-- With zero digits the local FFT estimate can use left magnitude
zero. Nearest conversion then implies the exact integer error is zero. -/
private theorem error_zero (t : Twiddles) (a : AddressData stock) (i : RoundIdx)
    (old : Stored) (rows : KeyBlock stock) (h : ¬ Live a i old) :
    (t.library stock).error i a old rows = 0 := by
  rw [Library.error]
  split
  · rfl
  funext b j
  let y := column (selector (a.key i)) rows b
  have hd (z : Row stock) (k : Index) : digits a i old z k = 0 :=
    not_ne_iff.mp fun hn => h ⟨z,k,hn⟩
  have hy : ∀ z k, |(y z k:ℝ)| ≤ 2^31 := fun _ _ => signed_small _
  obtain ⟨q⟩ := (t.library_local admissible (d := 45) (by decide +kernel) .nearest).batch
    (digits a i old) y (digits_small a i old) hy j
  have hc : Fintype.card (Row stock) = 6 := by simp [Row,stock,tfhepp]
  have he := q.approx (L := 0) (d := 45) (by decide) (by rw [hc]; decide)
    (fun z k => by simp [hd]) hy (by rw [hc]; decide) (by simp)
  have hz := he.integer_error (by positivity) (cap := 0) (by
    norm_num [Words.Fourier.allowance, Conversion.radius])
  rw [Nat.cast_zero, abs_nonpos_iff] at hz
  exact hz

theorem advance_idle (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block)
    (h : ¬ Live a i old) :
    advance t s x a i old W = fun b j => old b j % 2^32 := by
  let n := (t.library stock).numerical s (stock_accuracy t) stock_caps
  have hd (b : Bool) (r : Fin stock.levels) (k : Index) :
      decompose stock.bgBits stock.levels (difference a i old) b r k = 0 :=
    not_ne_iff.mp fun hn => h ⟨(b,r),k,hn⟩
  change cmuxStep n.backend _ _ _ _ = _
  rw [n.step, cmuxStep, show n.cmux = (t.library stock).error from rfl, error_zero _ _ _ _ _ h]
  funext b j
  simp only [store, update, Pi.add_apply, extend_at, Pi.zero_apply, product,
    hd, zero_mul, Finset.sum_const_zero, add_zero]

def rowMask (W : Block) (z : Row stock) : Poly := fun k => (W z k).val

def ideal (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) : Poly := fun j =>
  old false j + ((∑ z, mulPoly (digits a i old z) (rowMask W z) j) +
    product (decompose stock.bgBits stock.levels (difference a i old))
      (diagonal stock.bgBits stock.levels (selector (a.key i))) false j.val)

private theorem product_mask (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) (j : Index) :
    product (decompose stock.bgBits stock.levels (difference a i old))
      (fun b r => extend (blockAt s x i W b r)) false j.val =
      ∑ z, mulPoly (digits a i old z) (rowMask W z) j := by
  rw [Fintype.sum_prod_type]
  simp only [mulPoly_apply, convolution, value, digits, rowMask, product, extend,
    blockAt, encryptZero, Bool.false_eq_true, ite_false]

theorem advance_mask (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i : RoundIdx) (old : Stored) (W : Block) :
    ∃ e : Poly, (∀ j, |e j| ≤ 17) ∧
      Congr (advance t s x a i old W false) (ideal a i old W + e) := by
  let n := (t.library stock).numerical s (stock_accuracy t) stock_caps
  let rows := blockAt s x i W
  refine ⟨n.cmux i a old (n.generated i rows) false, fun j => ?_, ?_⟩
  · have h := n.cmux_bound i a old (n.generated i rows) false j
    exact_mod_cast h
  · intro j
    have he : backend t s i a old (blockAt s x i W) false j =
        n.cmux i a old (n.generated i rows) false j := by
      change n.backend _ _ _ _ _ _ = _
      simp [Numerical.backend, contribution, product, extend, bodies]
      rfl
    unfold advance cmuxStep
    simp only [store, update, product_add, Pi.add_apply, extend_at, product_mask,
      he, ideal]
    exact Int.emod_emod _ _

theorem Congr.mul_left {x y : Poly} {q : ℤ} (h : Congr x y q) (d : Poly) :
    Congr (mulPoly d x) (mulPoly d y) q := by
  intro j
  rw [mulPoly_apply, mulPoly_apply, convolution, convolution]
  exact sum_modEq fun i => ((h _).mul_left _).mul_left _

def moveRow (r : Row stock) (u : Poly) : Equiv.Perm Block :=
  Equiv.piCongrRight fun z => Equiv.piCongrRight fun j =>
    addWord ((if z = r then u else 0) j)

theorem move_ideal (a : AddressData stock) (i : RoundIdx) (old : Stored)
    (r : Row stock) (u : Poly) (W : Block) :
    Congr (ideal a i old (moveRow r u W)) (ideal a i old W + mulPoly (digits a i old r) u) := by
  intro j
  have hm (z : Row stock) :
      Congr (rowMask (moveRow r u W) z) (rowMask W z + (if z = r then u else 0)) :=
    fun k => addWord_mod _ _
  have hs := sum_modEq (fun z => ((hm z).mul_left (digits a i old z)) j)
  simp only [map_add, apply_ite (mulPoly _), map_zero, Pi.add_apply, ite_apply, Pi.zero_apply,
    Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hs
  simp only [ideal, Pi.add_apply]
  rw [add_assoc, add_right_comm _ _ (mulPoly _ u j)]
  exact (hs.add_right _).add_left _

/-- A low digit outside the multiples of four yields much finer translations. -/
def Fine (a : AddressData stock) (i : RoundIdx) (old : Stored) : Prop :=
  ∃ j, (digits a i old (false, ⟨0, by decide +kernel⟩) j) % 4 ≠ 0

theorem fine_live {a : AddressData stock} {i : RoundIdx} {old : Stored}
    (h : Fine a i old) : Live a i old := by
  obtain ⟨j,hj⟩ := h
  exact ⟨(false, ⟨0, by decide +kernel⟩), j, fun he => hj (by rw [he]; decide)⟩

theorem no_fine {a : AddressData stock} {i : RoundIdx} {old : Stored}
    (h : ¬ Fine a i old) : Flat (difference a i old false) := by
  intro j
  have he : signedDigit 6 3 (difference a i old false j) 0 % 4 = 0 :=
    not_ne_iff.mp fun hn => h ⟨j,hn⟩
  norm_num [signedDigit, offset, halfStep, digit] at he
  omega

private theorem translate (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored) (r : Row stock) (q : ℤ)
    (image : ∀ z, ∃ u, Congr (shiftDiff (angle a k) (mulPoly (digits a i old r) u)) (q • z)) :
    Spreads (fun W => difference a k (advance t s x a i old W) false) q := by
  let m := angle a k
  refine ⟨fun W => shiftDiff m (ideal a i old W), fun z => ?_⟩
  obtain ⟨u, hu⟩ := image z
  refine ⟨moveRow r u, fun W l => ?_⟩
  obtain ⟨e,he,hc⟩ := advance_mask t s x a i old (moveRow r u W)
  refine ⟨shiftDiff m e l, ?_, ?_⟩
  · rw [shiftDiff_apply, Pi.sub_apply, rot_apply, value]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_sign, one_mul]
    exact (add_le_add (he _) (he _)).trans (by decide)
  · dsimp only
    rw [diff_eq]
    apply (show _ ≡ _ [ZMOD 2^32] from Int.emod_emod _ _).trans
    apply ((hc.shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_right
    apply (((move_ideal a i old r u W).shifted m) l).trans
    rw [map_add, Pi.add_apply]
    apply Int.ModEq.add_left
    simpa only [Pi.smul_apply, smul_eq_mul] using hu l

/-- Choose just one nonzero row of the previous gadget decomposition.
Its mask can shift the ideal difference in every coefficient at once.
Only the two FFT component errors in that difference remain, each
bounded by 17. The target k need not be the next active round. -/
theorem advance_spreads (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored)
    (hl : Live a i old) (hr : angle a k % 2048 ≠ 0) :
    Spreads (fun W => difference a k (advance t s x a i old W) false) := by
  obtain ⟨r,j,hj⟩ := hl
  let d := digits a i old r
  let m := angle a k
  have hb : |d j| ≤ 32 := by
    have h := digits_small a i old r j
    have hn : maxDigit stock = 32 := by decide +kernel
    rw [hn] at h
    exact_mod_cast h
  exact translate t s x a i k old r 128 (mask_image d j hj hb m hr)

theorem advance_fine (t : Twiddles) (s : Setup stock) (x : Errors stock)
    (a : AddressData stock) (i k : RoundIdx) (old : Stored)
    (hl : Fine a i old) (hr : angle a k % 2048 ≠ 0) :
    Spreads (fun W => difference a k (advance t s x a i old W) false) 8 := by
  obtain ⟨j,hj⟩ := hl
  exact translate t s x a i k old (false, ⟨0,by decide +kernel⟩) 8
    (mask_image_fine _ j hj _ hr)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive
