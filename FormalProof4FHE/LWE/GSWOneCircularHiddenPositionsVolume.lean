import FormalProof4FHE.LWE.GSWOneCircularHiddenPositionsRecovery

/-! # Enough possible messages at distance twice the scale -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

/-! ## Reindexing by the visible key and by the complementary sphere -/

section

variable {n : ℕ}
local notation "words" => Bits n
local notation "sets" => Finset (Fin n)

abbrev Choices (n j : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard j)

theorem volume (j : ℕ) : Fintype.card (Choices n j) = n.choose j := by
  unfold Choices
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem size {j : ℕ} (x : Choices n j) : x.val.card = j :=
  (Finset.mem_powersetCard.mp x.property).2

theorem undo (t : words) (U : sets) : FreshSphere.flip (FreshSphere.flip t U) U = t := by
  funext i
  by_cases hi : i ∈ U <;> simp [FreshSphere.flip,hi]

theorem spread (j : ℕ) (s : words) (f : words → ℝ) :
    (𝔼 t ∈ sphere s j, f t) = 𝔼 x : Choices n j, f (FreshSphere.flip s x.val) := by
  symm
  refine Finset.expect_bij (fun x _ ↦ FreshSphere.flip s x.val) ?_ (fun _ _ ↦ rfl) ?_ ?_
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [NativeShort.dist,flip_eq,size x]⟩
  · intro x _ y _ he
    apply Subtype.ext
    simpa only [flip_eq] using congrArg (NativeShort.dif s) he
  intro t ht
  have hh : (NativeShort.dif s t).card = j := (Finset.mem_filter.mp ht).2
  refine ⟨⟨NativeShort.dif s t,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hh⟩⟩,
    Finset.mem_univ _,FreshSphere.flip_inv s t⟩

theorem swap (j : ℕ) (f : words → words → ℝ) :
    (𝔼 s, 𝔼 t ∈ sphere s j, f s t) =
      𝔼 t, 𝔼 x : Choices n j, f (FreshSphere.flip t x.val) t := by
  simp_rw [spread]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  let e := Function.Involutive.toPerm (fun s : words ↦ FreshSphere.flip s x.val) (fun s ↦ undo s x.val)
  refine Fintype.expect_equiv e _ _ fun s ↦ ?_
  change _ = f (FreshSphere.flip (FreshSphere.flip s x.val) x.val) (FreshSphere.flip s x.val)
  rw [undo]

def invert (t : words) : words := fun i ↦ !(t i)

theorem inverse (j : ℕ) (hj : j ≤ n) (f : words → words → ℝ) :
    (𝔼 s, 𝔼 t ∈ sphere s j, f s t) =
      𝔼 s, 𝔼 t ∈ sphere s (n-j), f s (invert t) := by
  have he (s t : words) : NativeShort.dist s (invert t) = n - NativeShort.dist s t := by
    have hh : NativeShort.dif s (invert t) = (NativeShort.dif s t)ᶜ := by
      ext i
      cases ha : s i <;> cases hb : t i <;> simp [NativeShort.mem_dif,invert,ha,hb]
    rw [NativeShort.dist,hh,Finset.card_compl,Fintype.card_fin,NativeShort.dist]
  have hi (t : words) : invert (invert t) = t := by funext; simp [invert]
  refine Finset.expect_congr rfl fun s _ ↦ Finset.expect_bij' (fun t _ ↦ invert t)
    (fun t _ ↦ invert t) ?_ ?_ (fun t _ ↦ hi t) (fun t _ ↦ hi t) (fun t _ ↦ by rw [hi])
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,(Finset.mem_filter.mp ht).2]⟩
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he,(Finset.mem_filter.mp ht).2]; omega⟩

end

/-! ## Volume and precision for a linear number of changes -/

section

open FreshSphere (order)
open PrecisionGates (twoWidths)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

def reachNear (k : ℕ) := 2*(k+1)
def reachFar (k : ℕ) := 16*(k+1)
def advice (k : ℕ) := 2*order k * (k+1)

theorem next_log {g : ℕ} (hg : 128 ≤ g) : 8*logWidth g ≤ g := by
  have hh (a : ℕ) (ha : 7 ≤ a) : 8*(a+1)+1 ≤ 2^a := by
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a _ ih => rw [pow_succ]; omega
  have ha : 7 ≤ Nat.log 2 (g+1) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hb := (hh _ ha).trans (Nat.pow_log_le_self 2 (by omega : g+1 ≠ 0))
  unfold logWidth
  omega

theorem short (k j : ℕ) (hg : 128 ≤ order k) (hj : j ≤ reachFar k) :
    8*(bits k j + 1) ≤ 5*order k + 40 := by
  let g := order k
  let a := g/2 + 4 + logWidth g
  have hu : 2*j ≤ 2^(g+6) := by
    have hv : k+1 < 2^(g+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show g+6 = g+1+5 by omega,pow_add]
    unfold reachFar at hj
    omega
  have hp : exponent k < 2^(logWidth g * 2) := by
    have ht : g+1 < 2^logWidth g := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_mul]
    exact (show exponent k ≤ (g+1)^2 from
      (Nat.mul_le_mul_left _ (Nat.log_le_self _ _)).trans_eq (sq _).symm).trans_lt
        (Nat.pow_lt_pow_left ht (by decide))
  have he : 2*j*exponent k < 2^a * 2^a := by
    refine ((Nat.mul_le_mul_right _ hu).trans_lt
      (Nat.mul_lt_mul_of_pos_left hp (by positivity))).trans_le ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have hb : bits k j ≤ a := Nat.clog_le_of_le_pow (Nat.sqrt_lt.mpr he)
  have hl := next_log hg
  unfold a g at hb
  omega

theorem long (k j : ℕ) (hj : j ≤ dimension k) :
    bits k j + 1 ≤ 5 * order k + 8 := by
  have hh : 2*exponent k ≤ dimension k := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    exact Nat.mul_le_mul_left _ ((LocalReserve.square_budget k).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hs : 2*j*exponent k ≤ dimension k * dimension k := by
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul hj hh
  have hu : Nat.sqrt (2*j*exponent k) ≤ dimension k := by
    rw [← Nat.lt_succ_iff,Nat.sqrt_lt]
    nlinarith
  exact Nat.succ_le_succ ((Nat.clog_mono_right _ (Nat.succ_le_succ hu)).trans
    (FreshSphere.cost k))

theorem choose (k r : ℕ) (hg : 1 ≤ order k) (hr : r ≤ reachFar k) :
    2^(FreshSphere.bits k * r) ≤ (dimension k).choose r := by
  have he := FreshSphere.places k hg
  have ha : 16 * (2^FreshSphere.bits k + 1) ≤ 2*(k+1)^4 := by
    have := Nat.one_le_two_pow (n := FreshSphere.bits k)
    omega
  have hb := (Nat.mul_le_mul_right (2^FreshSphere.bits k + 1) hr).trans
    (show reachFar k * (2^FreshSphere.bits k+1) ≤ dimension k by
      rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,reachFar,
        mul_right_comm,pow_succ (k+1) 4,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ha)
  rw [pow_mul]
  exact FreshSphere.choose_lower (by rw [Nat.mul_add,mul_one] at hb; omega)

end

/-! ## Paying for side information on the smaller spheres -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

theorem within (k j : ℕ) (hg : 128 ≤ order k) (hk : 4096 ≤ k)
    (hj : reachNear k ≤ j) (hc : j ≤ dimension k / 2) :
    Enough k (twoWidths (atRoot k)) j ((dimension k).choose j) (2 ^ advice k) := by
  have ha := FreshSphere.aux k hk
  let d := twoWidths (atRoot k)
  let g := order k
  let b := bits k j + 1
  have hstep (r : ℕ) (hr : r ≤ reachFar k) (hs : r ≤ j)
      (hh : advice k + (b*d + 2*k) ≤ FreshSphere.bits k * r) :
      Enough k d j ((dimension k).choose j) (2^advice k) := by
    rw [Enough,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hh).trans
      ((choose k r (by omega) hr).trans (FreshSphere.monotone hs hc))
  by_cases hm : j ≤ reachFar k
  · refine hstep (reachNear k) (by unfold reachNear reachFar; omega) hj ?_
    have hy := Nat.mul_le_mul (short k j hg hm) ha
    change 8*b*(2*d) ≤ (5*g+40)*(17*(k+1)) at hy
    have he : 16*(2*g + 2)+(5*g+40)*17 ≤ 16*(FreshSphere.bits k * 2) := by
      unfold FreshSphere.bits g
      omega
    have hx := Nat.mul_le_mul_right (k+1) he
    change 2*g*(k+1) + (b*d + 2*k) ≤ FreshSphere.bits k * (2*(k+1))
    nlinarith only [hx,hy]
  refine hstep (reachFar k) le_rfl (by omega) ?_
  have hy := Nat.mul_le_mul (long k j (by omega)) ha
  change b*(2*d) ≤ (5*g+8)*(17*(k+1)) at hy
  have he : 2*(2*g + 2)+(5*g+8)*17 ≤ 2*(FreshSphere.bits k * 16) := by
    unfold FreshSphere.bits g
    omega
  have hx := Nat.mul_le_mul_right (k+1) he
  change 2*g*(k+1) + (b*d + 2*k) ≤ FreshSphere.bits k * (16*(k+1))
  nlinarith only [hx,hy]

theorem room : ∀ᶠ i in atTop, 2*reachNear i ≤ dimension i ∧
    ∀ j, reachNear i ≤ j → j ≤ dimension i / 2 →
      Enough i (twoWidths (atRoot i)) j ((dimension i).choose j) (2 ^ advice i) := by
  filter_upwards [FreshSphere.room,eventually_ge_atTop 4096,eventually_ge_atTop (2^128)]
    with i hi hk hg
  have hl : 128 ≤ order i := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs := hi.1
  unfold FreshSphere.radius at hs
  exact ⟨by unfold reachNear; omega,fun j ↦ within i j hl hk⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenPositions
