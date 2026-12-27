import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCellsMoment

/-! # Adaptive access to arbitrary tables of Boolean functions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
open Prediction NativeLevel NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeSparse (flag_bound)

/-! ## Counting answers even when a reported bit is repeated -/

section

variable {n l w v : ℕ}
local notation "Label" => Free l w × Bits l
local notation "A" => Bits l → Free l w
local notation "Code" => Bits n → Bits l

noncomputable def outside (S : Free l w) (x : Bits l) : Bits l :=
  fun i ↦ if i ∈ S.val then false else x i

theorem agree (S : Free l w) (x y : Bits l) :
    outside S y = outside S x ↔ (∀ i ∉ S.val, y i = x i) := by
  constructor
  · intro he i hi
    simpa [outside,hi] using congrFun he i
  intro h
  funext i
  unfold outside
  split
  · rfl
  exact h i ‹_›

noncomputable def label (L : A) (x : Bits l) : Label := (L x, outside (L x) x)

def Stable (L : A) :=
  ∀ x y, (∀ i ∉ (L x).val, y i = x i) → L y = L x

theorem same_label {L : A} (h : Stable L) (x y) :
    label L y = label L x ↔ outside (L x) y = outside (L x) x := by
  simp only [label,Prod.mk.injEq]
  exact ⟨fun ⟨he,hu⟩ ↦ by rwa [he] at hu,fun he ↦ by
    have hl := h x y ((agree _ _ _).mp he)
    exact ⟨hl,by rwa [hl]⟩⟩

noncomputable def fill (L : A) (y : Set.range (label L) × Bits w) :=
  vary y.1.val.1 y.1.val.2 y.2

theorem reconstruct {L : A} (h : Stable L) (q : Set.range (label L)) (x : Bits w) :
    label L (fill L (q,x)) = q.val := by
  obtain ⟨q,y,rfl⟩ := q
  change label L (vary (L y) (outside (L y) y) x) = label L y
  apply (same_label h _ _).mpr
  apply (agree _ _ _).mpr
  intro i hi
  rw [unchanged _ _ _ i hi]
  exact ite_eq_right hi

theorem fill_injective {L : A} (h : Stable L) : Function.Injective (fill L) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ he
  have hp : p = q := by
    apply Subtype.ext
    rw [← reconstruct h p x,he,reconstruct h]
  subst q
  have hx : x = y := ExactMoment.vary_inj p.val.1 p.val.2 he
  rw [hx]

theorem label_count {L : A} (h : Stable L) (hv : v+w = l) :
    Fintype.card (Set.range (label L)) ≤ 2^v := by
  have he := Fintype.card_le_of_injective _ (fill_injective h)
  simp only [Fintype.card_prod,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^w)
  rwa [← pow_add,hv]

def cell (E : Code) (S : Free l w) (x y : Bits n) :=
  outside S (E y) = outside S (E x)

theorem read_report (E : Code) (hv : v+w = l)
    (H : Bits l → ℝ) (hh : ∀ s, |H s| ≤ 1) (hl : Leaves w H) :
    Reports (cell E (w := w)) v (H ∘ E) := by
  obtain ⟨L,hL⟩ := hl
  have hs : Stable L := fun x y h ↦ (hL x y h).1
  let B := fun x ↦ (⟨label L (E x),E x,rfl⟩ : Set.range (label L))
  have he (x y) : B y = B x ↔ outside (L (E x)) (E y) = outside (L (E x)) (E x) :=
    Subtype.ext_iff.trans (same_label hs _ _)
  refine ⟨fun x ↦ hh _,_,inferInstance,B,label_count hs hv,fun x y h ↦ ?_,fun x ↦ ?_⟩
  · exact (hL _ _ ((agree _ _ _).mp ((he x y).mp h))).2
  exact ⟨L (E x),funext fun y ↦ propext (he x y)⟩

end

/-! ## Choosing a table and querying it adaptively -/

section

variable {n l w v : ℕ}
local notation "A" => Bits l → Free l w
local notation "Code" => Bits n → Bits l

variable {I : Type}
def dictionary (E : I → Code) (j : I × Free l w) := cell (E j.1) j.2

theorem selected (E : I → Code) (hv : v+w = l) (i : I)
    (H : Bits l → ℝ) (hh : ∀ s, |H s| ≤ 1) (hl : Leaves w H) :
    Reports (dictionary E (w := w)) v (H ∘ E i) := by
  obtain ⟨hu,Q,hQ,L,hc,hs,he⟩ := read_report (E i) hv H hh hl
  refine ⟨hu,Q,hQ,L,hc,hs,fun x ↦ ?_⟩
  obtain ⟨S,hS⟩ := he x
  exact ⟨(i,S),hS⟩

theorem readable (E : I → Code) (hv : v+w = l) (i : I)
    {H : Bits l → ℝ} (h : Readable w H) :
    Dominated (dictionary E (w := w)) v (H ∘ E i) := by
  intro F
  obtain ⟨J,hJ,p,g,hp,ht,hg,hl,he⟩ := h
  have hn : (Finset.univ : Finset J).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ 𝔼 s, F s * g j (E i s)) hn
  refine ⟨_,selected E hv i (g j) (hg j) (hl j),?_⟩
  simp only [Function.comp_apply,he,Finset.mul_sum,mul_left_comm (F _) (p _),
    Finset.expect_sum_comm,← Finset.mul_expect]
  calc
    _ ≤ ∑ t, p t * (𝔼 s, F s * g j (E i s)) :=
      Finset.sum_le_sum fun t h ↦ mul_le_mul_of_nonneg_left (hj t h) (hp t)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

/-- A length-l word of arbitrary Boolean functions. On each input an
observer may pick the word and the query strategy, independently of the
orientations that supply the answers. -/
def Reads (E : I → Code) (w : ℕ) (P : Bits n → ℝ) :=
  ∃ i H, Readable w H ∧ P = H ∘ E i

theorem pull (E : I → Code) {P : Bits n → ℝ} (h : Reads E w P)
    (u : Bits n → Bits n) :
    Reads (fun i ↦ E i ∘ u) w (P ∘ u) := by
  obtain ⟨i,H,hh,rfl⟩ := h
  exact ⟨i,H,hh,rfl⟩

theorem dominated (E : I → Code) (hv : v+w = l) {P : Bits n → ℝ} (h : Reads E w P) :
    Dominated (dictionary E (w := w)) v P := by
  obtain ⟨i,H,hh,rfl⟩ := h
  exact readable E hv i hh

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {r a g b u k : ℕ} [Fintype I]
local notation "Rows" => Fin n → G

theorem questions (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ 2^r) (hG : Covers r G)
    (hg : Fintype.card G = 2^g) (hv : v+w = l)
    (hc : Fintype.card I * l.choose w ≤ 2^b)
    (h₁ : g+v+u+(k+1) ≤ n) (h₂ : b + 2^r*(2*g+(k+1)) ≤ a*u)
    (E : I → Code) (J : (Rows) → Bits n → ℝ) (h : ∀ T, Reads E w (J T)) :
    NativeRows.Pass r k J := by
  refine pass ht hr hG hg ?_ h₁ h₂ (dictionary E (w := w)) J
    (fun T ↦ dominated _ hv (h T))
  simpa only [Fintype.card_prod,free_card] using hc

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
