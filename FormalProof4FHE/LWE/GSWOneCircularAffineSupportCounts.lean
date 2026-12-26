import FormalProof4FHE.LWE.GSWOneCircularParityGridSecurity

/-! # Recovering pair counts from an approximate affine fit -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open NativeXor (Fits val)
open NativeShort (price ratio)

/-! ## Equal coordinate counts in an approximate affine description -/

section

variable {n q m W B : ℕ}
local notation "Key" => Bits n
local notation "Bag" => Finset (Bits n)
local notation "RingQ" => ZMod q

def ones (U : Bag) (i : Fin n) := U.filter (fun x ↦ x i = true)

theorem subset (U : Bag) (i : Fin n) : ones U i ⊆ U := Finset.filter_subset _ _

def Same (U V : Bag) : Prop :=
  U.card = V.card ∧ ∀ i, (ones U i).card = (ones V i).card

/-- Approximation by one affine form for each ordered pair on a set of keys.
The integer error is measured before reduction modulo q. -/
def Models (q W B : ℕ) (S : Bag) :=
  ∀ i j : Fin n, ∃ (f : Key → ZMod q) (e : Key → ℤ), Fits (· ∈ S) f ∧
    ∀ s ∈ S, |e s| ≤ B ∧ ((W:ZMod q) * (val (s i) * val (s j))) = f s + e s

theorem Models.mono {S U : Bag} (h : Models q W B S) (hu : U ⊆ S) :
    Models q W B U := by
  intro i j
  obtain ⟨f,e,⟨a,b,hf⟩,he⟩ := h i j
  exact ⟨f,e,⟨a,b,fun s hs ↦ hf s (hu hs)⟩,fun s hs ↦ he s (hu hs)⟩

theorem aggregate (U : Bag) (i : Fin n) :
    (∑ x ∈ U, binaryEmbed x : Fin n → RingQ) i = ((ones U i).card : RingQ) := by
  simp only [Finset.sum_apply,binaryEmbed,Finset.sum_boole,ones]

theorem forms {S U V : Bag} (hu : U ⊆ S) (hv : V ⊆ S) (hs : Same U V)
    {f : Key → RingQ} (hf : Fits (· ∈ S) f) :
    ∑ x ∈ U, f x = ∑ x ∈ V, f x := by
  obtain ⟨a,b,hf⟩ := hf
  have ht (H : Bag) (h : H ⊆ S) : ∑ x ∈ H, f x =
      (∑ x ∈ H, binaryEmbed x) ⬝ᵥ a + H.card • b := by
    rw [Finset.sum_congr rfl (fun x hx ↦ hf x (h hx)),Finset.sum_add_distrib,
      ← sum_dotProduct,Finset.sum_const]
  have hz : (∑ x ∈ U, binaryEmbed x : Fin n → RingQ) = ∑ x ∈ V, binaryEmbed x := by
    funext i
    rw [aggregate,aggregate,hs.2 i]
  rw [ht U hu,ht V hv,hz,hs.1]

theorem products (U : Bag) (i j : Fin n) :
    (∑ x ∈ U, (val (x i) : RingQ) * val (x j)) = ((ones (ones U i) j).card : RingQ) := by
  rw [ones,ones,Finset.filter_filter,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases x i <;> cases x j <;> simp [val]

theorem accumulated {U : Bag} (hu : U.card ≤ m) (e : Key → ℤ) (he : ∀ x ∈ U, |e x| ≤ B) :
    |∑ x ∈ U, e x| ≤ (m:ℤ)*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  gcongr

end

/-! ## Exact pair counts below the rounding threshold -/

section

variable {n q m W B : ℕ}
local notation "Bag" => Finset (Bits n)
local notation "RingQ" => ZMod q

/-- Error accumulation stays below one unit of the signal, and the
whole comparison fits without a wrap around the modulus. -/
def Separate (q W B m : ℕ) := 2*m*B < W ∧ (m+1)*W ≤ q

theorem rounded (h : Separate q W B m) {u v : ℕ} (hu : u ≤ m) (hv : v ≤ m)
    {z : ℤ} (hz : |z| ≤ 2*m*B)
    (he : (W:RingQ)*u - (W:RingQ)*v = z) : u = v := by
  have hf : |z| < (W:ℤ) := hz.trans_lt (by exact_mod_cast h.1)
  have hw : 0 < (W:ℤ) := (abs_nonneg _).trans_lt hf
  have hd : (q:ℤ) ∣ (W:ℤ)*((u:ℤ)-v) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,mul_sub,he,sub_self]
  have hn : |(W:ℤ)*((u:ℤ)-v) - z| < (q:ℤ) := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_of_pos hw]
    calc
      _ < (W:ℤ)*m + W :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr (by omega)) hw.le) hf
      _ = (m+1:ℤ)*W := by ring
      _ ≤ _ := by exact_mod_cast h.2
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]
    exact hn)
  rw [← sub_eq_zero.mp heq,abs_mul,abs_of_pos hw] at hf
  by_contra hne
  have hh : (1:ℤ) ≤ |(u:ℤ)-v| := by
    exact Int.add_one_le_of_lt (abs_pos.mpr (by omega))
  exact (not_le_of_gt hf) (le_mul_of_one_le_right hw.le hh)

theorem Same.split {S U V : Bag} (hs : Same U V) (hu : U ⊆ S) (hv : V ⊆ S)
    (ht : S.card ≤ m) (h : Separate q W B m) (hm : Models q W B S) (i : Fin n) :
    Same (ones U i) (ones V i) := by
  refine ⟨hs.2 i,?_⟩
  intro j
  obtain ⟨f,e,hf,he⟩ := hm i j
  have ht' {H : Bag} (hh : H ⊆ S) := (Finset.card_le_card hh).trans ht
  have ha {H : Bag} (hh : H ⊆ S) :
      (W:RingQ)*(ones (ones H i) j).card = (∑ x ∈ H, f x) + ↑(∑ x ∈ H, e x) := by
    rw [← products,Finset.mul_sum,Int.cast_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ (he x (hh hx)).2
  have hb {H : Bag} (hh : H ⊆ S) :=
    accumulated (B := B) (ht' hh) e (fun x hx ↦ (he x (hh hx)).1)
  refine rounded h (ht' ((subset _ _).trans ((subset _ _).trans hu)))
    (ht' ((subset _ _).trans ((subset _ _).trans hv)))
    (z := (∑ x ∈ U, e x) - ∑ x ∈ V, e x) ?_ ?_
  · exact (abs_sub _ _).trans (by linarith [hb hu,hb hv])
  rw [ha hu,ha hv,forms hu hv hs hf,Int.cast_sub]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.AffineSupport
