import FormalProof4FHE.LWE.GSWOneCircularWalkLocalBound

/-! # Adaptive pair records and the cost of testing their consistency -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.PairRecord

open MarkedCells (Pairs)
open BlockChoice (support Draw)
open WalkLocal (Restricted Bounded Agrees)

/-! ## Detecting active cells in a graph chosen by the read record -/

section
variable {n r b : ℕ}
local notation "Graph" => Pairs n
local notation "Edge" => Triangle.Index n
local notation "Pos" => Fin n
local notation "Sites" => Finset (Fin n)
local notation "Place" => Fin r
local notation "Layout" => Fin r × Fin b ↪ Fin n
local notation "X" => Draw r b

def active (U : Sites) : Graph :=
  Finset.univ.filter fun c ↦ (Half.pair c).1 ∈ U ∧ (Half.pair c).2 ∈ U

theorem mem (U : Sites) (c : Edge) :
    c ∈ active U ↔ (Half.pair c).1 ∈ U ∧ (Half.pair c).2 ∈ U := by
  simp [active]

theorem slot (U : Sites) (i j : Pos) (h : i ≠ j) :
    Triangle.slot i j h ∈ active U ↔ i ∈ U ∧ j ∈ U := by
  rw [mem,Triangle.slot,Half.pair_rank]
  rcases lt_or_gt_of_ne h with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
  rw [min_eq_right h.le,max_eq_left h.le]
  exact and_comm

def meets (G : Graph) (i j : Pos) : Prop :=
  ∃ h : i ≠ j, Triangle.slot i j h ∈ G

def relation (e : Layout) (x : X) (G : Graph) (u v : Place) :=
  meets G (e (u,x u)) (e (v,x v))

theorem empty (e : Layout) (x : X) (G : Graph) :
    PairWalk.empty (relation e x G) ↔ Disjoint (active (support e x)) G := by
  rw [Finset.disjoint_left]
  constructor
  · intro he c ha hg
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
    rw [mem,Half.pair_rank] at ha
    obtain ⟨⟨u,_,rfl⟩,⟨v,_,rfl⟩⟩ : (∃ u ∈ Finset.univ, e (u,x u) = i) ∧
        (∃ v ∈ Finset.univ, e (v,x v) = j) :=
      ⟨Finset.mem_image.mp ha.1,Finset.mem_image.mp ha.2⟩
    apply he u v
    refine ⟨h.ne,?_⟩
    simpa [Triangle.slot,min_eq_left h.le,max_eq_right h.le] using hg
  intro hd u v
  rintro ⟨h,hg⟩
  exact hd ((slot _ _ _ h).mpr ⟨(BlockChoice.mem _ _ _ _).mpr rfl,
    (BlockChoice.mem _ _ _ _).mpr rfl⟩) hg

theorem iff_empty (e : Layout) (x : X) (T G : Graph) :
    active (support e x) ∩ G = T ↔
      T ⊆ active (support e x) ∧ T ⊆ G ∧ PairWalk.empty (relation e x (G \ T)) := by
  rw [empty,Finset.disjoint_left]
  constructor
  · rintro rfl
    refine ⟨Finset.inter_subset_left,Finset.inter_subset_right,?_⟩
    intro c hc hh
    exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mpr ⟨hc,(Finset.mem_sdiff.mp hh).1⟩)
  rintro ⟨ha,hg,hd⟩
  exact Finset.Subset.antisymm (fun c hc ↦ by
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hc
    by_contra ht
    exact hd h1 (Finset.mem_sdiff.mpr ⟨h2,ht⟩)) (Finset.subset_inter ha hg)

end

/-! ## Only one record contributes to the truncated test -/

section
variable {n r b : ℕ}
local notation "Graph" => Pairs n
local notation "Layout" => Fin r × Fin b ↪ Fin n
local notation "X" => Draw r b

def Stable (G : Graph → Graph) (f : Graph → ℝ) :=
  ∀ S T, S ∩ G S = T ∩ G S → G S = G T ∧ f S = f T

def choices (n d : ℕ) : Finset (Pairs n) :=
  Finset.univ.filter fun T ↦ T.card ≤ d

theorem few (n d : ℕ) (hd : d ≤ n.choose 2) :
    (choices n d).card ≤ 2^d * (n^2)^d := by
  have hn : n.choose 2 ≤ n^2 := Nat.choose_le_pow _ _
  refine (SparseClique.few_le (n := n.choose 2) d hd).trans ?_
  rw [mul_comm _ (2^d)]
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _))

noncomputable def trim (d : ℕ) (H : Graph) (G : Graph → Graph) (f : Graph → ℝ) :=
  if (H ∩ G H).card ≤ d then f H else 0

noncomputable def cell (H T : Graph) (G : Graph → Graph) (f : Graph → ℝ) :=
  if T ⊆ H ∧ T ⊆ G T then f T else 0

theorem expansion (d : ℕ) (H : Graph) {G : Graph → Graph} {f : Graph → ℝ}
    (hs : Stable G f) :
    trim d H G f = ∑ T ∈ choices n d, if H ∩ G T = T then f T else 0 := by
  let V := H ∩ G H
  have hV : V ∩ G H = V := Finset.inter_eq_left.mpr Finset.inter_subset_right
  have hh := hs H V hV.symm
  have he (T : Graph) (hc : H ∩ G T = T) : T = V := by
    have ht : T ∩ G T = H ∩ G T := by
      nth_rw 1 [← hc]
      rw [Finset.inter_assoc,Finset.inter_self]
    exact hc.symm.trans (congrArg (H ∩ ·) (hs T H ht).1)
  rw [Finset.sum_congr rfl (g := fun T ↦ if V = T then f H else 0) (by
    intro T _
    by_cases hc : H ∩ G T = T
    · rw [ite_eq_left hc,ite_eq_left (he T hc).symm,he T hc,hh.2]
    rw [ite_eq_right hc,ite_eq_right (show V ≠ T by
      rintro rfl
      exact hc (by rw [← hh.1]))])]
  simp [choices,trim,V]

theorem split_record (d : ℕ) (e : Layout) (x : X) {G : Graph → Graph} {f : Graph → ℝ}
    (hs : Stable G f) :
    trim d (active (support e x)) G f = ∑ T ∈ choices n d,
      cell (active (support e x)) T G f *
        (if PairWalk.empty (relation e x (G T \ T)) then 1 else 0) := by
  rw [expansion d _ hs]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [iff_empty,cell,← and_assoc]
  split_ifs <;> simp_all

end

/-! ## Testing an adaptive record with a bound on local information -/

section
variable {n r b : ℕ}
local notation "Graph" => Pairs n
local notation "Place" => Fin r

variable {A : Type}
local notation "Op" => (A → ℝ) →ₗ[ℝ] ℝ

def weighted (L : Op) (g : A → ℝ) : Op where
  toFun f := L (fun x ↦ g x * f x)
  map_add' f h := by simp only [Pi.add_apply,mul_add,WalkLocal.combine]
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm (g _) a,WalkLocal.scalar]

theorem unit {L : Op} (h : Bounded L) {g : A → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    Bounded (weighted L g) := by
  intro f ε he hf
  refine h _ _ he fun x ↦ ?_
  rw [abs_mul]
  exact (mul_le_mul (hg x) (hf x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

noncomputable def price (n d m j : ℕ) (ε : ℝ) :=
  ((choices n d).card:ℝ) * WalkLocal.price m j ε

variable (e : Fin r × Fin b ↪ Fin n) (p : A → Draw r b)
    (G : A → Pairs n → Pairs n) (f : A → Pairs n → ℝ)

noncomputable def coef (T : Graph) (a : A) := cell (active (support e (p a))) T (G a) (f a)

def links (T : Graph) (a : A) := relation e (p a) (G a T \ T)

theorem tested [NeZero r] {h : ℕ} [NeZero h] {L : Op} {d m j c : ℕ} {ε : ℝ}
    (hl : Bounded L) (hf : ∀ x T, |f x T| ≤ 1) (hs : ∀ x, Stable (G x) (f x))
    (he : 0 ≤ ε) (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m^2*h) (hb : h+m*j ≤ c)
    (hd : ∀ T ∈ choices n d,
      Restricted (weighted L (coef e p G f T)) (links e p G T) c ε) :
    |L (fun x ↦ trim d (active (support e (p x))) (G x) (f x))| ≤ price n d m j ε := by
  let Z := fun T (x : A) ↦ coef e p G f T x * (if PairWalk.empty (links e p G T x) then 1 else 0)
  have hz : (fun x ↦ trim d (active (support e (p x))) (G x) (f x)) =
      ∑ T ∈ choices n d, Z T := by
    funext x
    rw [split_record d _ _ (hs x),Finset.sum_apply]
    rfl
  rw [hz,map_sum,price]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun T ht ↦ ?_
  have hu : ∀ x, |coef e p G f T x| ≤ 1 := by
    intro x
    rw [coef,cell]
    split
    · exact hf _ _
    norm_num
  exact WalkLocal.test (unit hl hu) he (hd T ht) hh hr hm hb

theorem related (T : Graph) {U : Finset Place} {x y : A}
    (hG : G x T = G y T) (hp : ∀ i ∈ U, p x i = p y i) :
    Agrees (links e p G T) U x y := by
  intro i hi j hj
  unfold links relation
  rw [hG,hp i hi,hp j hj]

theorem local_eq (T : Graph) {U : Finset Place} {w : A → ℝ}
    (hw : WalkLocal.Local (links e p G T) U w) {x y : A}
    (hG : G x T = G y T) (hf : f x T = f y T) (hp : ∀ i ∈ U, p x i = p y i)
    (ht : T ⊆ active (support e (p x)) ↔ T ⊆ active (support e (p y))) :
    coef e p G f T x * w x = coef e p G f T y * w y := by
  simp only [hw.2 x y (related e p G T hG hp),coef,cell,hG,hf,ht]

theorem local_unit (T : Graph) {U : Finset Place} {w : A → ℝ}
    (hw : WalkLocal.Local (links e p G T) U w) (hf : ∀ x, |f x T| ≤ 1) (x : A) :
    |coef e p G f T x * w x| ≤ 1 := by
  rw [coef,cell]
  split
  · rw [abs_mul]
    exact (mul_le_mul (hf x) (hw.1 x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.PairRecord
