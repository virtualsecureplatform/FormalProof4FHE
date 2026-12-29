import FormalProof4FHE.LWE.GSWOneCircularCellBalanceSecurity

/-! # Omitting one coordinate per term on a grid of mask shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open SparseSigns (high)
open NativeParity (offset)
open GroupGraph (cell)
open PairDirections (line accept)

open CellBalance (Stable Matches)

/-! ## Averaging sums of periodic functions on parallel fibers -/

section

variable {A Y α : Type} [AddCommGroup A] [AddCommGroup Y] [Fintype α]

noncomputable def move (p : A →+ Y) (a b : A) (h : p a = p b) : p.ker :=
  ⟨a-b,AddMonoidHom.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩

theorem term (p : A →+ Y) [Fintype p.ker] (a b : A) (h : p a = p b) (f : A → ℝ)
    (hf : Function.Periodic f b) :
    (𝔼 r : p.ker, f (r.val+a)) = 𝔼 r : p.ker, f r.val := by
  refine Fintype.expect_equiv (Equiv.addRight (move p a b h)) _ _ fun r ↦ ?_
  change f (r.val+a) = f (r.val+(a-b))
  rw [← hf (r.val+(a-b)),add_assoc,sub_add_cancel]

theorem approximation {A' : Type} [Fintype A'] [Nonempty A']
    {f g : A' → ℝ} {ε : ℝ} (h : ∀ i, |f i - g i| ≤ ε) :
    |(𝔼 i, f i) - 𝔼 i, g i| ≤ ε := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ h i)

/-- The approximants need no sign, size or uniformity bound. -/
theorem fiber (p : A →+ Y) [Fintype p.ker] (a : A) (f : A → ℝ) (g : α → A → ℝ) {ε : ℝ}
    (hg : ∀ r, |f r - ∑ i, g i r| ≤ ε)
    (hp : ∀ i, ∃ b, p a = p b ∧ Function.Periodic (g i) b) :
    |(𝔼 r : p.ker, f (r.val+a)) - 𝔼 r : p.ker, f r.val| ≤ 2*ε := by
  have hh : (𝔼 r : p.ker, ∑ i, g i (r.val+a)) = 𝔼 r : p.ker, ∑ i, g i r.val := by
    rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨b,hb,hi⟩ := hp i
    exact term p a b hb _ hi
  rw [two_mul]
  refine (abs_sub_le _ (𝔼 r : p.ker, ∑ i, g i (r.val+a)) _).trans (add_le_add ?_ ?_)
  · exact approximation fun r ↦ hg (r.val+a)
  rw [hh,abs_sub_comm]
  exact approximation fun r ↦ hg r.val

end

/-! ## Weighted sums that omit one coordinate per term -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def phase (s : Ks) (G : V →+ Tr) : V →+ Y where
  toFun z := offset s (G z)
  map_zero' := by simp [offset]
  map_add' a b := by rw [map_add,CellBalance.offset_add]

/-- On each grid one may choose a different expansion. Group the terms by
one omitted coordinate, and collect all scalar factors into the terms. -/
def Cylinders (D : offer) (G : V →+ Tr) (ε : ℝ) :=
  ∀ X : Tr, ∃ T : I → V → ℝ,
    (∀ z, |accept k D (X+G z) - ∑ t, T t z| ≤ ε) ∧
    ∀ t (c : R), Function.Periodic (T t) (Pi.single t c)

theorem stable {D : offer} {G : V →+ Tr} {ε : ℝ} {s : Ks} {u : Y}
    (h : Cylinders k D G ε) (i : I)
    (hp : ∀ t, ∃ c : R, phase k s G (Pi.single t c) = u) :
    Stable k D s u (2*ε) := by
  let p := phase k s G
  obtain ⟨c,hc⟩ := hp i
  let a : V := Pi.single i c
  have ha : p a = u := hc
  have hx : ∀ r : p.ker, offset s (G (r.val+a)) = u := by
    intro r
    change p (r.val+a) = u
    rw [map_add,AddMonoidHom.mem_ker.mp r.property,zero_add,ha]
  have hy : ∀ r : p.ker, offset s (G r.val) = 0 :=
    fun r ↦ AddMonoidHom.mem_ker.mp r.property
  have hh : Matches k D (fun r : p.ker ↦ G (r.val+a)) (fun r : p.ker ↦ G r.val) (2*ε) := by
    intro X
    obtain ⟨T,hg,hs⟩ := h X
    have ht : ∀ t, ∃ b, p a = p b ∧ Function.Periodic (T t) b := by
      intro t
      obtain ⟨b,hb⟩ := hp t
      exact ⟨_,ha.trans hb.symm,hs t b⟩
    have hf := fiber p a (fun z ↦ accept k D (X+G z)) T hg ht
    exact hf
  simpa only [sub_zero] using CellBalance.stable k hx hy hh

end

/-! ## Halving all high product shifts -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "L" => PrecisionBudget.span k
local notation "I" => Fin (dimension k)
local notation "w" => width (FreeSet.index k)
local notation "Col" => Fin (count k)

theorem margin (hk : 1 ≤ k) : w < W := by
  have hl : L ≤ k := Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero k))
  have hr : FreeSet.rounds k < k := by
    have hp : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
    exact (Nat.log_lt_self _ (by omega : L ≠ 0)).trans_le hl
  have hj : FreeSet.index k < k := by
    have hu : FreeSet.index k * FreeSet.index k < k*k :=
      (Nat.sqrt_le _).trans_lt ((Nat.mul_le_mul_right _ hl).trans_lt
        (Nat.mul_lt_mul_of_pos_left hr hk))
    nlinarith
  exact Nat.pow_lt_pow_left (Nat.succ_lt_succ hj) (by decide)

noncomputable def half (i j : I) (c : Col) : R :=
  match NativeHints.address k c with
  | none => 0
  | some (a,b,l) =>
      if a = i ∧ b = j ∧ a ≠ b ∧ W-w ≤ l.val then (2:R)^(l.val-1) else 0

theorem twice (hk : 1 ≤ k) (i j : I) : (2:R) • half k i j = cell k i j := by
  funext c
  rw [Pi.smul_apply,smul_eq_mul]
  unfold half cell
  cases NativeHints.address k c with
  | none => exact mul_zero _
  | some t =>
    rcases t with ⟨a,b,l⟩
    dsimp only
    split
    · rename_i h
      have ht : 0 < l.val := lt_of_lt_of_le (by have := margin k hk; omega) h.2.2.2
      rw [← pow_succ',Nat.sub_add_cancel ht]
    · exact mul_zero _

end

/-! ## Two possible step sizes for each binary mask coordinate -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def grid (v : Y) (a : V) (b : R) : V →+ Tr where
  toFun z := line k (z-(∑ t, z t) • a) ((∑ t, z t)*b) v
  map_zero' := by ext <;> simp [line]
  map_add' x z := by
    ext <;> simp [line,Finset.sum_add_distrib,add_mul,sub_mul]
    ring

theorem single (v : Y) (a : V) (b : R) (s : Ks) (c : R) (t : I)
    (ha : b + binaryEmbed s ⬝ᵥ a = 2) :
    offset s (grid k v a b (Pi.single t c)) = (c * (2 - binaryEmbed s t)) • v := by
  change offset s (line k _ _ v) = _
  rw [PairDirections.signal,dotProduct_sub,dotProduct_single,dotProduct_smul]
  simp only [Pi.single_apply,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,smul_eq_mul]
  rw [← ha]
  congr 1
  ring

theorem both (v : Y) (a : V) (b : R) (s : Ks) (t : I)
    (ha : b + binaryEmbed s ⬝ᵥ a = 2) :
    ∃ c : R, offset s (grid k v a b (Pi.single t c)) = (2:R) • v := by
  refine ⟨if s t then 2 else 1,?_⟩
  rw [single k _ _ _ _ _ _ ha]
  cases h : s t <;> simp [binaryEmbed,h]
  norm_num

end

/-! ## Changing an endpoint mask while leaving the response fixed -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def Covers (D : offer) (i j : I) (ε : ℝ) :=
  Cylinders k D (grid k (half k i j) (Pi.single i 2) 0) ε ∨
  Cylinders k D (grid k (half k i j) (Pi.single j 2) 0) ε ∨
  Cylinders k D (grid k (half k i j) 0 2) ε

theorem shift (hk : 1 ≤ k) {D : offer} {a : V} {b : R} {ε : ℝ} {i j : I} {s : Ks}
    (h : Cylinders k D (grid k (half k i j) a b) ε) (ha : b + binaryEmbed s ⬝ᵥ a = 2) :
    Stable k D s (cell k i j) (2*ε) := by
  apply stable k h i
  intro t
  rw [← twice k hk]
  exact both k _ _ _ _ _ ha

theorem anchored (hk : 1 ≤ k) {D : offer} {ε : ℝ} {i j : I} {s : Ks}
    (h : Covers k D i j ε) (hi : s i = true) (hj : s j = true) :
    Stable k D s (cell k i j) (2*ε) := by
  rcases h with ht|ht|ht
  · exact shift k hk ht (by simp [binaryEmbed,dotProduct_single,hi])
  · exact shift k hk ht (by simp [binaryEmbed,dotProduct_single,hj])
  exact shift k hk ht (by simp)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskCylinders
