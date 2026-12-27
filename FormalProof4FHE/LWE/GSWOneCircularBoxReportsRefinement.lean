import FormalProof4FHE.LWE.GSWOneCircularBoxReportsParts

/-! # Small descriptions of the refined classes of a rectangular transcript -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BoxReports
open Prediction NativeMoment
open AdaptiveCells (Reports Dominated)

/-! ## Describing refined classes by two alternatives per live block -/

section

variable {n u w : ℕ} {I : Type}
local notation "X" => Bits n
local notation "Words" => Fin n → Fin (2^w)
local notation "Code" => Bits n ↪ (Fin n → Fin (2^w))
local notation "Cell" => Bits n → Prop
local notation "Grid" => Fin n → Finset (Fin (2^w))

abbrev Alternatives (n w u : ℕ) :=
  (S : Free n u) × (↥S.val → Fin (2^w) × Fin (2^w))

theorem alternatives_card :
    Fintype.card (Alternatives n w u) = n.choose u * 2^(2*w*u) := by
  simp only [Alternatives,Fintype.card_sigma,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,size_free,Finset.sum_const,Finset.card_univ,Finset.card_powersetCard,
    smul_eq_mul,← pow_add,← pow_mul,two_mul]

noncomputable def describe (p : Alternatives n w u) (z : Words) : Grid :=
  fun i ↦ if hi : i ∈ p.1.val then {z i,(p.2 ⟨i,hi⟩).1,(p.2 ⟨i,hi⟩).2} else {z i}

theorem encoded {E : Code} {B : Grid} {S : Free n u} {x : X}
    (hs : S.val ⊆ active B) (hx : x ∈ space E B) :
    ∃ p : Alternatives n w u, thin B S (E x) = describe p (E x) := by
  have he (i : ↥S.val) := encode_bucket ((space_iff _ _ _).mp hx i.val)
    (Finset.mem_filter.mp (hs i.property)).2
  choose a b hab using he
  refine ⟨⟨S,fun i ↦ (a i,b i)⟩,?_⟩
  funext i
  by_cases hi : i ∈ S.val
  · ext t
    simpa only [thin,describe,ite_eq_left hi,dite_eq_left hi,Finset.mem_insert] using
      Iff.of_eq (congrArg (fun P ↦ t ∈ P) (hab ⟨i,hi⟩))
  simp [thin,describe,hi]

noncomputable def slice (u : ℕ) (E : Code) (B : Grid) (x : X) : Finset X :=
  if h : u ≤ (active B).card then
    space E (thin B (choose_free B h).choose (E x))
  else {x}

theorem slice_mem {E : Code} {B : Grid} {x : X}
    (hx : x ∈ space E B) : x ∈ slice u E B x := by
  unfold slice
  split
  · exact (space_iff _ _ _).mpr fun i ↦ (thin_inside (choose_free B ‹_›).choose_spec hx i).1
  exact Finset.mem_singleton_self _

theorem slice_replay {E : Code} {B : Grid} {x y : X}
    (hx : x ∈ space E B) (hy : y ∈ slice u E B x) :
    y ∈ space E B ∧ slice u E B y = slice u E B x := by
  by_cases ha : u ≤ (active B).card
  · simp only [slice,dite_eq_left ha] at hy ⊢
    obtain ⟨hm,he⟩ := thin_replay (choose_free B ha).choose_spec hx hy
    exact ⟨hm,congrArg (space E) he⟩
  simp only [slice,dite_eq_right ha,Finset.mem_singleton] at hy
  subst y
  exact ⟨hx,rfl⟩

theorem slice_size {E : Code} {B : Grid} {x : X} (h : Full E B) (hx : x ∈ space E B) :
    2^u ≤ (slice u E B x).card ∨ (space E B).card ≤ 2^(w*u) := by
  unfold slice
  split
  · exact .inl (thin_volume h (choose_free B ‹_›).choose_spec hx)
  exact .inr (fewer h (lt_of_not_ge ‹_›))

abbrev Index (I : Type) (n w u : ℕ) := Option (I × Alternatives n w u)

def menu (E : I → Code) : Index I n w u → X → Cell
  | none, x, y => y = x
  | some (i,p), x, y => y ∈ space (E i) (describe p (E i x))

theorem slice_menu (E : I → Code) (i : I) {B : Grid} {x : X}
    (hx : x ∈ space (E i) B) :
    ∃ p : Index I n w u, (fun y ↦ y ∈ slice u (E i) B x) = menu E p x := by
  by_cases ha : u ≤ (active B).card
  · obtain ⟨p,hp⟩ := encoded (choose_free B ha).choose_spec hx
    refine ⟨some (i,p),?_⟩
    funext y
    simp only [slice,dite_eq_left ha,hp,menu]
  refine ⟨none,?_⟩
  funext y
  simp only [slice,dite_eq_right ha,Finset.mem_singleton,menu]

end

/-! ## Counting large refined classes and small initial classes separately -/

section

variable {n u v : ℕ} {Q : Type}
local notation "X" => Bits n

noncomputable def fiber (L : X → Q) (z : Q) : Finset X :=
  Finset.univ.filter fun y ↦ L y = z

theorem fiber_iff (L : X → Q) (z : Q) (x : X) :
    x ∈ fiber L z ↔ L x = z := by simp [fiber]

theorem few_big (p : X → Q) (hu : u ≤ n) :
    ((Finset.univ.image p).filter fun z ↦ 2^u ≤ (fiber p z).card).card ≤ 2^(n-u) := by
  let B := (Finset.univ.image p).filter fun z ↦ 2^u ≤ (fiber p z).card
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^u)
  calc
    B.card * 2^u = ∑ _ ∈ B, 2^u := by simp
    _ ≤ ∑ z ∈ B, (fiber p z).card :=
      Finset.sum_le_sum fun _ hz ↦ (Finset.mem_filter.mp hz).2
    _ ≤ (Finset.univ : Finset X).card := by
      unfold fiber
      rw [Finset.sum_card_fiberwise_eq_card_filter Finset.univ B p]
      exact Finset.card_filter_le _ _
    _ = _ := by
      rw [← pow_add,Nat.sub_add_cancel hu]
      simp [Bits]

theorem few_small [Fintype Q] (L : X → Q) (hc : Fintype.card Q ≤ 2^v) (t : ℕ) :
    (Finset.univ.filter fun x ↦ (fiber L (L x)).card ≤ 2^t).card ≤ 2^(v+t) := by
  let C := Finset.univ.filter fun z ↦ (fiber L z).card ≤ 2^t
  have he : (Finset.univ.filter fun x ↦ (fiber L (L x)).card ≤ 2^t) =
      Finset.univ.filter fun x ↦ L x ∈ C := by ext; simp [C]
  rw [he,← Finset.sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _ ∈ C, 2^t := Finset.sum_le_sum fun _ hz ↦ (Finset.mem_filter.mp hz).2
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul,pow_add]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_univ C).trans hc)

theorem refine_count [Fintype Q] {t : ℕ} {Z : Type} (L : X → Q) (p : X → Z)
    (hc : Fintype.card Q ≤ 2^v) (hv : v+t+u ≤ n)
    (h : ∀ x, 2^u ≤ (fiber p (p x)).card ∨ (fiber L (L x)).card ≤ 2^t) :
    (Finset.univ.image p).card ≤ 2^(n-u+1) := by
  let A := Finset.univ.filter fun x ↦ (fiber L (L x)).card ≤ 2^t
  let B := (Finset.univ.image p).filter fun z ↦ 2^u ≤ (fiber p z).card
  have he : Finset.univ.image p ⊆ B ∪ A.image p := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases h x with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hl⟩)
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hx,hr⟩))
  rw [pow_succ,mul_two]
  refine (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (few_big p (by omega)) ?_))
  exact Finset.card_image_le.trans ((few_small L hc t).trans (Nat.pow_le_pow_right
    (by decide) (by omega)))

end

/-! ## Rectangular transcripts give small report menus -/

section

variable {n r a k b g : ℕ}
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Rows" => Fin n → G
local notation "M" => 2^r

variable {u v w c : ℕ} {I : Type}
local notation "X" => Bits n
local notation "Code" => Bits n ↪ (Fin n → Fin (2^w))
local notation "Cell" => Bits n → Prop
local notation "Fn" => Bits n → ℝ
local notation "Grid" => Fin n → Finset (Fin (2^w))

/-- Each answer class is a Cartesian product in the selected coordinates.
The code can change between leaves. An empty class imposes no condition. -/
def Boxes (E : I → Code) (v : ℕ) (J : Fn) :=
  (∀ x, |J x| ≤ 1) ∧ ∃ (Q : Type) (_ : Fintype Q) (L : X → Q) (i : Q → I) (B : Q → Grid),
    Fintype.card Q ≤ 2^v ∧ (∀ x y, L y = L x → J y = J x) ∧
    ∀ x, Full (E (i (L x))) (B (L x)) ∧
      fiber L (L x) = space (E (i (L x))) (B (L x))

theorem replay {p : X → Finset X}
    (hm : ∀ x, x ∈ p x) (hs : ∀ x y, y ∈ p x → p y = p x) (x : X) :
    fiber p (p x) = p x := by
  ext y
  rw [fiber_iff]
  exact ⟨fun he ↦ he ▸ hm y,hs x y⟩

theorem refine_boxes {E : I → Code} {J : Fn}
    (hv : v+w*u+u ≤ n) (h : Boxes E v J) :
    Reports (menu E (u := u)) (n-u+1) J := by
  obtain ⟨hj,Q,hQ,L,i,B,hc,hl,hb⟩ := h
  let p := fun x ↦ slice u (E (i (L x))) (B (L x)) x
  have hx (x) : x ∈ space (E (i (L x))) (B (L x)) := by
    rw [← (hb x).2,fiber_iff]
  have hm (x) : x ∈ p x := slice_mem (hx x)
  have hs (x y) (hy : y ∈ p x) : L y = L x ∧ p y = p x := by
    obtain ⟨hs,he⟩ := slice_replay (hx x) hy
    rw [← (hb x).2,fiber_iff] at hs
    exact ⟨hs,by unfold p; rw [hs,he]⟩
  have he := replay hm (fun x y hy ↦ (hs x y hy).2)
  have ht : (Finset.univ.image p).card ≤ 2^(n-u+1) := by
    convert refine_count L p hc hv ?_ using 3
    intro x
    rw [he,(hb x).2]
    exact slice_size (hb x).1 (hx x)
  let Z := Finset.univ.image p
  let a := fun x ↦ (⟨p x,Finset.mem_image_of_mem p (Finset.mem_univ x)⟩ : ↥Z)
  have ha (x y) : a y = a x ↔ y ∈ p x := by
    change (⟨p y,_⟩ : ↥Z) = ⟨p x,_⟩ ↔ _
    rw [Subtype.mk.injEq,← fiber_iff,he]
  refine ⟨hj,↥Z,inferInstance,a,?_,fun x y h ↦ hl x y (hs x y ((ha x y).mp h)).1,fun x ↦ ?_⟩
  · simpa only [Fintype.card_coe] using ht
  obtain ⟨z,hz⟩ := slice_menu (u := u) E _ (hx x)
  exact ⟨z,(funext fun y ↦ propext (ha x y)).trans hz⟩

theorem precompose {C : I → X → Cell} {J : Fn}
    (h : Reports C v J) (f : X → X) :
    Reports (fun i x y ↦ C i (f x) (f y)) v (J ∘ f) := by
  obtain ⟨hj,Q,hQ,L,hc,hl,he⟩ := h
  refine ⟨fun x ↦ hj _,Q,hQ,L ∘ f,hc,fun x y h ↦ hl _ _ h,fun x ↦ ?_⟩
  obtain ⟨i,hi⟩ := he (f x)
  exact ⟨i,funext fun y ↦ congrFun hi (f y)⟩

/-- A convex combination of strategies. Decisions during each strategy
may use the view and all the preceding answers. -/
def Strategies (E : I → Code) (v : ℕ) (J : Fn) :=
  ∃ (Z : Type) (_ : Fintype Z) (p : Z → ℝ) (H : Z → Fn),
    (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 1 ∧ (∀ z, Boxes E v (H z)) ∧
      ∀ x, J x = ∑ z, p z * H z x

theorem pure {E : I → Code} {J : Fn} (h : Boxes E v J) : Strategies E v J :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ J,fun _ ↦ zero_le_one,
    by simp,fun _ ↦ h,by simp⟩

theorem dominated {E : I → Code} {J : Fn} (hv : v+w*u+u ≤ n)
    (h : Strategies E v J) (f : X → X) :
    Dominated (fun i x y ↦ menu E (u := u) i (f x) (f y)) (n-u+1) (J ∘ f) := by
  intro F
  obtain ⟨Z,hZ,p,H,hp,ht,hs,he⟩ := h
  have hn : (Finset.univ : Finset Z).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ 𝔼 s, F s * H j (f s)) hn
  refine ⟨_,precompose (refine_boxes hv (hs j)) f,?_⟩
  simp only [Function.comp_apply,he,Finset.mul_sum,mul_left_comm (F _) (p _),
    Finset.expect_sum_comm,← Finset.mul_expect]
  calc
    _ ≤ ∑ t, p t * (𝔼 s, F s * H j (f s)) :=
      Finset.sum_le_sum fun t h ↦ mul_le_mul_of_nonneg_left (hj t h) (hp t)
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

theorem pass [Fintype I] (ht : 0 < r) (hr : (16*2^(a+10))^2 ≤ M)
    (hG : Covers r G) (hg : Fintype.card G = 2^g)
    (hc : Fintype.card I * (n.choose u * 2^(2*w*u)) + 1 ≤ 2^b)
    (hv : v+w*u+u ≤ n) (h₁ : g+(n-u+1)+c+(k+1) ≤ n)
    (h₂ : b + M*(2*g+(k+1)) ≤ a*c) (E : I → Code) (J : (Rows) → Fn)
    (h : ∀ T, Strategies E v (J T)) (f : X → X) :
    NativeRows.Pass r k (fun T ↦ J T ∘ f) := by
  refine AdaptiveCells.pass ht hr hG hg ?_ h₁ h₂ _ _ (fun T ↦ dominated hv (h T) f)
  simpa only [Index,Fintype.card_option,Fintype.card_prod,alternatives_card] using hc

end

end FormalProof4FHE.LWE.GSWOneCircular.BoxReports
