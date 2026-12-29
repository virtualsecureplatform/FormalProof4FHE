module
public import FormalProof4FHE.HasteBoots.WhirOrdinary
public import FormalProof4FHE.HasteBoots.WhirAuxLinear

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEtaAgreement
open WhirIncidence WhirAgreement WhirAuxLinear
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {n D A δ : ℕ}
abbrev Rows (F : Type) (n : ℕ) (δ : ℕ := 4) := Fin (δ+1) → Fin n → F
abbrev Witness (F : Type) [Field F] (δ : ℕ := 4) := Fin (δ+1) → F[X]

def batch (y : Rows F n δ) (z : F) := fun i => combine (fun j => y j i) z
def join (r : Witness F δ) (z : F) := ∑ j, C (z^j.val) * r j
def hit (xs : Fin n → F) (y : Rows F n δ) (p : Point F) (i : Fin n) :=
  p.2.eval (xs i) = batch y p.1 i

theorem join_degree {r : Witness F δ} (h : ∀ j, (r j).natDegree ≤ D) (z : F) :
    (join r z).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ (fun j _ => (natDegree_C_mul_le _ _).trans (h j))

theorem join_eval (r : Witness F δ) (z x : F) :
    (join r z).eval x = combine (fun j => (r j).eval x) z := by
  simp only [join,combine,eval_finsetSum,eval_mul,eval_C]

def Certified (xs : Fin n → F) (y : Rows F n δ) (D : ℕ)
    (extra : Witness F δ → Finset F) (p : Point F) :=
  ∃ r : Witness F δ, (∀ j, (r j).natDegree ≤ D) ∧ p.2 = join r p.1 ∧
    (∀ i, hit xs y p i ↔ ∀ j, (r j).eval (xs i) = y j i) ∧ p.1 ∉ extra r

def diff (xs : Fin n → F) (y : Rows F n δ) (r : Witness F δ) (i : Fin n) :=
  fun j => (r j).eval (xs i) - y j i

theorem exact_hit (xs : Fin n → F) (y : Rows F n δ) (r : Witness F δ) (p : Point F)
    (e : p.2 = join r p.1) (i : Fin n) (ok : ¬ trap (diff xs y r i) p.1) :
    hit xs y p i ↔ ∀ j, (r j).eval (xs i) = y j i := by
  unfold hit batch
  rw [e,join_eval]
  constructor
  · intro h j
    have zero : combine (diff xs y r i) p.1 = 0 := by
      simpa only [combine,diff,mul_sub,sum_sub_distrib] using congrArg
        (fun v => v - combine (fun l => y l i) p.1) h |>.trans (sub_self _)
    exact sub_eq_zero.mp (recover _ _ ok zero j)
  · intro h
    rw [show (fun j => (r j).eval (xs i)) = (fun j => y j i) from funext h]

variable [Fintype F] (xs : Fin n → F) (y : Rows F n δ) (extra : Witness F δ → Finset F)

def loss (n : ℕ) (δ : ℕ := 4) := n*δ+δ

/-- When more than D columns are shared, either one linear functional
separates a row from the restricted code, or all rows have fixed witnesses.
In both cases a degree-δ root bound controls all remaining bad challenges. -/
theorem common_bound (distinct : Function.Injective xs) (extraBound : ∀ r, (extra r).card ≤ δ)
    (s : Finset (Point F)) (degree : ∀ p ∈ s, p.2.natDegree ≤ D)
    (bad : ∀ p ∈ s, ¬ Certified xs y D extra p)
    (many : D < (fixed s (hit xs y)).card) :
    s.card ≤ loss n δ := by
  let cols := fixed s (hit xs y)
  have agrees (p) (hp : p ∈ s) (i) (hi : i ∈ cols) : p.2.eval (xs i) = batch y p.1 i :=
    (mem_filter.mp hi).2 p hp
  have inj : Set.InjOn Prod.fst (s : Set (Point F)) := by
    intro a ha b hb e
    refine Prod.ext e (unique_on xs (batch y a.1) distinct cols many (degree a ha)
      (degree b hb) (agrees a ha) ?_)
    rw [e]
    exact agrees b hb
  rw [← card_image_of_injOn inj]
  let U := code xs D 0 ⟨cols,Nat.zero_le _⟩
  by_cases all : ∀ j, y j ∈ U
  · have lift (j) : ∃ r : F[X], r.natDegree ≤ D ∧ ∀ i ∈ cols, r.eval (xs i) = y j i := all j
    choose r dr hr using lift
    let errors := fun i => univ.filter (trap (diff xs y r i))
    have size : (univ.biUnion errors).card ≤ n*δ := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s := univ) (fun i _ => count (diff xs y r i))
    refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add size (extraBound r)))
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    by_contra miss
    have eq : p.2 = join r p.1 := by
      apply unique_on xs (batch y p.1) distinct cols many (degree p hp) (join_degree dr _) (agrees p hp)
      intro i hi
      rw [join_eval]
      simp only [batch,fun j => hr j i hi]
    apply bad p hp
    refine ⟨r,dr,eq,fun i => exact_hit xs y r p eq i ?_,fun h => miss (mem_union_right _ h)⟩
    exact fun h => miss (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  · push Not at all
    obtain ⟨j,hj⟩ := all
    obtain ⟨f,ne,sub⟩ := Submodule.exists_le_ker_of_notMem hj
    refine (card_le_card ?_).trans ((count (fun l => f (y l))).trans (by unfold loss; omega))
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    have m : batch y p.1 ∈ U := ⟨p.2,degree p hp,agrees p hp⟩
    have h := LinearMap.mem_ker.mp (sub m)
    have e : batch y p.1 = ∑ l, p.1^l.val • y l := by
      funext i
      simp only [batch,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [e,map_sum] at h
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [combine,map_smul,smul_eq_mul] using h, j,ne⟩

def Bad (D A : ℕ) (p : Point F) := p.2.natDegree ≤ D ∧
  A ≤ (matchesAt xs (batch y p.1) p.2).card ∧ ¬ Certified xs y D extra p

def sheet (s : Finset (Point F)) (w : ℕ) :=
  ∀ j ∉ fixed s (hit xs y), cover (slice s (hit xs y) j) w (cut (hit xs y))

variable {R : ℕ} (distinct : Function.Injective xs) (extraBound : ∀ r, (extra r).card ≤ δ)
  (lo : D < A) (hi : A ≤ n) (ratio : n-D ≤ R*(A-D))

include distinct extraBound lo hi ratio

theorem shrink {s : Finset (Point F)} (bad : ∀ p ∈ s, Bad xs y extra D A p)
    {w : ℕ} (c : cut (hit xs y) s w) :
    s.card ≤ max (loss n δ) (R*w) := by
  by_cases enough : D < (fixed s (hit xs y)).card
  · exact (common_bound xs y extra distinct extraBound s (fun p h => (bad p h).1)
      (fun p h => (bad p h).2.2) enough).trans (le_max_left _ _)
  have many : frequent (hit xs y) A s := fun p h => (bad p h).2.1
  have b := incidence (D := D) (B := 1) (w := w) s _ many hi
    (Or.inl (le_of_not_gt enough)) (fun i h => by simpa using c i h)
  rw [mul_one] at b
  refine le_trans ?_ (le_max_right _ _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt lo)
  rw [mul_right_comm R]
  exact b.trans (Nat.mul_le_mul_right w ratio)

variable (le : R ≤ loss n δ)
include le

theorem curves {s : Finset (Point F)} (bad : ∀ p ∈ s, Bad xs y extra D A p)
    {w : ℕ} (c : cover s w (cut (hit xs y))) :
    s.card ≤ loss n δ * w := by
  rw [← mul_one s.card]
  apply aggregate c
  intro t sub v pos hc
  rw [mul_one]
  refine (shrink xs y extra distinct extraBound lo hi ratio (fun p hp => bad p (sub hp)) hc).trans ?_
  exact max_le (Nat.le_mul_of_pos_right _ pos) (Nat.mul_le_mul_right _ le)

variable (posR : 0 < R)
include posR

theorem sheets {s : Finset (Point F)} (bad : ∀ p ∈ s, Bad xs y extra D A p)
    {w : ℕ} (c : cover s w (sheet xs y)) :
    s.card ≤ R * loss n δ * w := by
  rw [← mul_one s.card]
  apply aggregate c
  intro t sub v pos hc
  have ht : ∀ p ∈ t, Bad xs y extra D A p := fun p hp => bad p (sub hp)
  have h : cut (hit xs y) t (loss n δ*v) := fun j hj =>
    curves xs y extra distinct extraBound lo hi ratio le (fun p hp => ht p (mem_filter.mp hp).1) (hc j hj)
  rw [mul_one,mul_assoc]
  refine (shrink xs y extra distinct extraBound lo hi ratio ht h).trans (max_le ?_ le_rfl)
  exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_mul_of_pos_left _ posR)

end
end FormalProof4FHE.HasteBoots.WhirEtaAgreement
