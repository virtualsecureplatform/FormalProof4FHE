import FormalProof4FHE.LWE.GSWOneCircularAdaptiveSumsSecurity

/-! # A common list of differences for many translated fibers -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftCover

/-! ## A simultaneous choice for every dense set -/

section

theorem grow (a b m : ℕ) : (b+m*a)*b^m ≤ b*(a+b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,← mul_assoc b]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+b) ih)
    nlinarith [Nat.zero_le (m*a*a*b^m)]

theorem half (a b m : ℕ) (hn : 0 < a+b) (hm : a+b ≤ m*a) : 2*b^m ≤ (a+b)^m := by
  by_cases hb : b = 0
  · have ht : m ≠ 0 := by rintro rfl; simp at hm; omega
    simp [hb,zero_pow ht]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hb)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (show b*2 ≤ b+m*a by omega)).trans (grow a b m)

theorem exists_list {Ω I : Type} [Fintype Ω] [Fintype I] [Nonempty Ω] (p : I → Ω → Prop)
    {m t : ℕ} (ht : Fintype.card I < 2^t)
    (hm : ∀ i, Fintype.card Ω ≤ m * Fintype.card {z // p i z}) :
    ∃ f : Fin (m*t) → Ω, ∀ i, ∃ j, p i (f j) := by
  by_contra! h
  let g : (Σ i, Fin (m*t) → {z // ¬p i z}) → Fin (m*t) → Ω :=
    fun e j ↦ (e.2 j).val
  have hg : Function.Surjective g := by
    intro f
    obtain ⟨i,hi⟩ := h f
    exact ⟨⟨i,fun j ↦ ⟨f j,hi j⟩⟩,rfl⟩
  have hc := Fintype.card_le_of_surjective _ hg
  simp only [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin] at hc
  have he (i : I) : 2^t * (Fintype.card {z // ¬p i z})^(m*t) ≤ (Fintype.card Ω)^(m*t) := by
    have hs : Fintype.card {z // p i z} + Fintype.card {z // ¬p i z} = Fintype.card Ω := by
      rw [Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le _)]
    have hu := half _ _ _ (hs.symm ▸ Fintype.card_pos : 0 < Fintype.card {z // p i z} +
      Fintype.card {z // ¬p i z}) (hs.le.trans (hm i))
    rw [hs] at hu
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left hu _
  have hu := Nat.mul_le_mul_left (2^t) hc
  rw [Finset.mul_sum] at hu
  have hd := hu.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ he i))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hd
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right ht (pow_pos Fintype.card_pos _))) hd

end

/-! ## Only a constant loss for the extra room used by a translation -/

section

theorem loss (a b m : ℕ) :
    (a+b)*(a+b)^m ≤ (a+b)*b^m + m*a*(a+b)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have h := Nat.mul_le_mul_right b ih
    nlinarith [Nat.zero_le (m*a*a*(a+b)^m)]

variable {n q : ℕ}

/-- Offset x in the small box can be translated by any vector with entries at most q. -/
abbrev Box (n q : ℕ) := Fin n → Fin ((2*n+1)*q)
abbrev Roomy (n q : ℕ) := Fin n → Fin (q+(2*n+1)*q)

theorem room (n q : ℕ) (hq : 0 < q) : Fintype.card (Roomy n q) ≤ 2 * Fintype.card (Box n q) := by
  simp only [Roomy,Box,Fintype.card_fun,Fintype.card_fin]
  have h := loss q ((2*n+1)*q) n
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < q+(2*n+1)*q by positivity)
  nlinarith [Nat.zero_le (q*(q+(2*n+1)*q)^n)]

theorem large {A L : Type} [Fintype A] [Fintype L] [Nonempty A] (f : A → L) :
    ∃ l : L, Fintype.card A ≤ Fintype.card L * Fintype.card {x // f x = l} := by
  have : Nonempty L := Nonempty.map f inferInstance
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.univ : Finset L)
    (fun l ↦ Fintype.card {x // f x = l}) Finset.univ_nonempty
  refine ⟨l,?_⟩
  have he : Function.Surjective (fun e : Σ l, {x // f x = l} ↦ e.2.val) :=
    fun x ↦ ⟨⟨f x,x,rfl⟩,rfl⟩
  refine (Fintype.card_le_of_surjective _ he).trans ?_
  rw [Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) hl

def offset (z : Fin n → ℕ) (hz : ∀ i, z i ≤ q) (x : Box n q) : Roomy n q :=
  fun i ↦ ⟨z i + (x i).val,Nat.add_lt_add_of_le_of_lt (hz i) (x i).isLt⟩

theorem injective (z : Fin n → ℕ) (hz : ∀ i, z i ≤ q) : Function.Injective (offset z hz) := by
  intro x y e
  funext i
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun e i)))

theorem box_nonempty (n q : ℕ) (hq : 0 < q) : Nonempty (Box n q) :=
  ⟨fun _ ↦ ⟨0,by positivity⟩⟩

theorem enough {L : Type} [Fintype L] (hq : 0 < q) (f : Box n q → L)
    (z : Fin n → ℕ) (hz : ∀ i, z i ≤ q) (p : Roomy n q × Roomy n q → Prop)
    (hp : ∀ x y, f x = f y → p (offset z hz x,offset 0 (fun _ ↦ Nat.zero_le _) y)) :
    Fintype.card (Roomy n q × Roomy n q) ≤
      (2 * Fintype.card L)^2 * Fintype.card {e // p e} := by
  have := box_nonempty n q hq
  obtain ⟨l,hl⟩ := large f
  let A := {x // f x = l}
  let g : A × A → {e // p e} := fun e ↦ ⟨_,hp e.1.val e.2.val (e.1.property.trans e.2.property.symm)⟩
  have hg : Function.Injective g := by
    intro x y e
    apply Prod.ext
    · exact Subtype.ext (injective z hz (congrArg (fun t ↦ t.val.1) e))
    exact Subtype.ext (injective 0 (fun _ ↦ Nat.zero_le _) (congrArg (fun t ↦ t.val.2) e))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ hg))
  rw [Fintype.card_prod,Fintype.card_prod,← sq,← sq,← mul_pow,mul_assoc]
  exact Nat.pow_le_pow_left ((room n q hq).trans (Nat.mul_le_mul_left 2 hl)) _

end

/-! ## Covering a collection of translated equalities by one list of differences -/

section
variable {n q t : ℕ} {R : Type} [Ring R]

def castWord {m : ℕ} (x : Fin n → Fin m) : Fin n → R := fun i ↦ ((x i).val:R)

theorem difference (z : Fin n → ℕ) (hz : ∀ i, z i ≤ q) (x y : Box n q) :
    (castWord (offset 0 (fun _ ↦ Nat.zero_le _) y) - castWord (offset z hz x) : Fin n → R)
      = castWord y - castWord x - (fun i ↦ (z i:R)) := by
  ext i
  simp only [Pi.sub_apply,castWord,offset,Pi.zero_apply,zero_add,Nat.cast_add]
  abel

def Expresses (q : ℕ) (L : Type) (p : (Fin n → R) → Prop) :=
  ∃ z : Fin n → ℕ, (∀ i, z i ≤ q) ∧ ∃ f : Box n q → L,
    ∀ x y, f x = f y → p (castWord y - castWord x - (fun i ↦ (z i:R)))

theorem simultaneous {I L : Type} [Fintype I] [Fintype L]
    (hq : 0 < q) (ht : Fintype.card I < 2^t) (p : I → (Fin n → R) → Prop)
    (hp : ∀ i, Expresses q L (p i)) :
    ∃ v : Fin ((2 * Fintype.card L)^2 * t) → (Fin n → R), ∀ i, ∃ j, p i (v j) := by
  have : Nonempty (Roomy n q) := ⟨fun _ ↦ ⟨0,by positivity⟩⟩
  let project : Roomy n q × Roomy n q → (Fin n → R) := fun e ↦ castWord e.2 - castWord e.1
  have he (i : I) : Fintype.card (Roomy n q × Roomy n q) ≤
      (2 * Fintype.card L)^2 * Fintype.card {e // p i (project e)} := by
    obtain ⟨z,hz,f,hf⟩ := hp i
    refine enough hq f z hz _ ?_
    intro x y h
    simp only [project,difference]
    exact hf x y h
  obtain ⟨g,hg⟩ := exists_list (fun i e ↦ p i (project e)) ht he
  exact ⟨project ∘ g,hg⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftCover
