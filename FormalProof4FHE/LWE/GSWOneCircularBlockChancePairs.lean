import FormalProof4FHE.LWE.GSWOneCircularFreshBlockMeanSecurity

/-! # The probability of touching a set of pairs -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockChance
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

/-! ## A block of fixed size sampled by a uniform permutation -/

section

variable {n : ℕ}
local notation "X" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
variable (H : Finset (Fin n))

def block (π : Perm) : Finset X := H.map π.toEmbedding

theorem card (π : Perm) : (block H π).card = H.card := Finset.card_map _

noncomputable def ticket (x y : X) (π : Perm) : ℝ :=
  if Meets (block H π) (x,y) then 1 else 0

noncomputable def freq (x y : X) : ℝ := 𝔼 π, ticket H x y π

theorem change (σ : Perm) (x y : X) : freq H x y = freq H (σ x) (σ y) := by
  apply Fintype.expect_equiv (Equiv.mulLeft σ)
  intro π
  have h (i : X) : σ i ∈ block H (σ * π) ↔ i ∈ block H π := by
    simp only [block,Finset.mem_map,Equiv.coe_toEmbedding,Equiv.Perm.mul_apply,
      Equiv.apply_eq_iff_eq]
  change ticket H x y π = ticket H (σ x) (σ y) (σ * π)
  simp [ticket,Meets,h]
  congr 1

theorem same {x y u v : X} (h : x ≠ y) (g : u ≠ v) :
    freq H x y = freq H u v := by
  let σ := Equiv.swap x u
  have hu : σ x = u := Equiv.swap_apply_left _ _
  have hy : u ≠ σ y := hu ▸ σ.injective.ne h
  rw [change H σ,hu,change H (Equiv.swap (σ y) v) u (σ y),
    Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hy g]

theorem diag (x : X) : freq H x x = 0 := by simp [freq,ticket,Meets]

theorem row (x : X) (π : Perm) : (∑ y, ticket H x y π) =
    if x ∈ block H π then ↑(H.card - 1 : ℕ) else 0 := by
  by_cases hx : x ∈ block H π
  · rw [ite_eq_left hx]
    have h (y : X) : ticket H x y π = if y ∈ (block H π).erase x then 1 else 0 := by
      simp [ticket,Meets,hx,ne_comm, and_comm]
    simp_rw [h]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      Finset.card_erase_of_mem hx,card,nsmul_eq_mul,mul_one]
  · simp [ticket,Meets,hx]

theorem count (π : Perm) :
    (∑ x, ∑ y, ticket H x y π) = (H.card : ℝ) * ↑(H.card - 1 : ℕ) := by
  simp_rw [row]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,card,
    nsmul_eq_mul]

theorem total : (∑ x, ∑ y, freq H x y) = (H.card : ℝ) * ↑(H.card - 1 : ℕ) := by
  simp only [freq,← Finset.expect_sum_comm,count,Finset.expect_const,Finset.univ_nonempty]

theorem exact_count {x y : X} (h : x ≠ y) :
    n * (↑(n - 1 : ℕ) : ℝ) * freq H x y = (H.card : ℝ) * ↑(H.card - 1 : ℕ) := by
  have hrow (u : X) : (∑ v, freq H u v) = ↑(n - 1 : ℕ) * freq H x y := by
    have he (v : X) : freq H u v = if u ≠ v then freq H x y else 0 := by
      by_cases hv : u = v
      · simp [hv,diag]
      · rw [ite_eq_left hv,same H hv h]
    simp_rw [he]
    rw [← Finset.sum_filter,Finset.filter_ne,Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← total]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end

/-! ## A union bound for sets of pairs -/

section

variable {n : ℕ}
local notation "X" => Fin n
local notation "Perm" => Equiv.Perm (Fin n)
variable (H : Finset (Fin n))

variable (V : Finset (Fin n × Fin n))
variable (J : Type) [Fintype J] [Nonempty J]

def touched (H : Finset X) (V : Finset (X × X)) (J : Type) : Set (Perm × J) :=
  {u | ∃ p ∈ V, Meets (block H u.1) p}

theorem freq_le (x y : X) :
    n * (↑(n - 1 : ℕ) : ℝ) * freq H x y ≤ (H.card : ℝ) * ↑(H.card - 1 : ℕ) := by
  by_cases h : x = y
  · rw [h,diag,mul_zero]
    positivity
  exact (exact_count H h).le

theorem union_le :
    RareShift.chance (touched H V J) ≤ ∑ p ∈ V, freq H p.1 p.2 := by
  have h (π : Perm) (j : J) :
      (if (π,j) ∈ touched H V J then (1:ℝ) else 0) ≤ ∑ p ∈ V, ticket H p.1 p.2 π := by
    have hp (p : X × X) (_ : p ∈ V) : 0 ≤ ticket H p.1 p.2 π := by
      unfold ticket
      split <;> norm_num
    split
    · next hh =>
      obtain ⟨p,hv,ht⟩ := hh
      refine le_trans ?_ (Finset.single_le_sum hp hv)
      rw [ticket,ite_eq_left ht]
    · exact Finset.sum_nonneg hp
  unfold RareShift.chance freq
  rw [← Finset.univ_product_univ,Finset.expect_product,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun π _ ↦ Finset.expect_le Finset.univ_nonempty (fun j _ ↦ h π j)

theorem weighted :
    n * (↑(n - 1 : ℕ) : ℝ) * RareShift.chance (touched H V J) ≤
      (V.card : ℝ) * (↑H.card * ↑(H.card - 1 : ℕ)) := by
  refine (mul_le_mul_of_nonneg_left (union_le H V J) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have he := Finset.sum_le_sum (s := V) (fun p _ ↦ freq_le H p.1 p.2)
  simpa only [Finset.sum_const,nsmul_eq_mul] using he

def Room (n m r l : ℕ) := 2*l*r*(m*(m-1)) ≤ n*(n-1)

theorem small {r l : ℕ} (hn : 2 ≤ n) (hr : V.card ≤ r) (hf : Room n H.card r l) :
    (l:ℝ) * RareShift.chance (touched H V J) ≤ 1/2 := by
  have hn' : 0 < n-1 := by omega
  have hg : 2*l*(V.card*(H.card*(H.card-1))) ≤ n*(n-1) := by
    rw [← mul_assoc]
    refine le_trans ?_ hf
    gcongr
  have ht : 2*(l:ℝ)*(V.card*(↑H.card * ↑(H.card-1 : ℕ))) ≤ n * (↑(n-1 : ℕ) : ℝ) := by
    exact_mod_cast hg
  have hu := (mul_le_mul_of_nonneg_left (weighted H V J) (by positivity : (0:ℝ) ≤ 2*l)).trans ht
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) * ↑(n-1 : ℕ) by positivity)
  linarith

theorem enough {m r l : ℕ} (hn : 2 ≤ n) (h : 4*l*r*m^2 ≤ n^2) :
    Room n m r l := by
  unfold Room
  have he : n^2 ≤ 2*(n*(n-1)) := by
    rw [sq,← mul_assoc,mul_comm 2 n,mul_assoc]
    exact Nat.mul_le_mul_left n (by omega)
  have hh : 2*(2*l*r*(m*(m-1))) ≤ 4*l*r*m^2 := by
    calc
      _ ≤ 2*(2*l*r*(m*m)) := by gcongr; omega
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left (hh.trans (h.trans he)) (by decide)

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockChance
