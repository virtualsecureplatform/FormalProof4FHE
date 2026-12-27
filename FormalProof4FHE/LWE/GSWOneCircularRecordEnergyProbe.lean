import FormalProof4FHE.LWE.GSWOneCircularPairRecordBound

/-! # Diagonal Walsh bounds for truncated adaptive records -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.RecordEnergy

open MarkedCells (Pairs)
open BlockChoice (support Draw)
open WalkLocal (Restricted Bounded Agrees)

open GSWSelfKey Prediction
open NativeDiagonal (probe)
open PairRecord (active coef links trim Stable)

/-! ## A signed mean of diagonal Walsh coefficients -/

section
variable {n r b : ℕ}
local notation "X" => Draw r b
local notation "View" => Draw r b × Bits n → ℝ
local notation "Op" => (Draw r b × Bits n → ℝ) →ₗ[ℝ] ℝ

variable (key : Draw r b → Bits n) (a : Draw r b → ℝ)

noncomputable def form : Op where
  toFun f := 𝔼 i, a i * probe (key i) (fun z ↦ f (i,z))
  map_add' f g := by
    simp only [probe,Pi.add_apply,mul_add,Finset.expect_add_distrib]
  map_smul' c f := by
    simp only [probe,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp only [mul_left_comm _ c,← Finset.mul_expect]

theorem abs_form (f : View) (ha : ∀ i, |a i| ≤ 1) :
    |form key a f| ≤ 𝔼 i, |probe (key i) (fun z ↦ f (i,z))| := by
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i)

theorem bounded [NeZero b] (ha : ∀ i, |a i| ≤ 1) :
    Bounded (form key a) := by
  intro f δ _ hf
  refine (abs_form key a f ha).trans (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  rw [probe]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  rw [abs_mul,NativeDiagonal.signs]
  split <;> simpa using hf (i,z)

theorem dual (f : View) : ∃ a : X → ℝ, (∀ i, |a i| ≤ 1) ∧
    (𝔼 i, |probe (key i) (fun z ↦ f (i,z))|) = form key a f := by
  let w (i : X) := probe (key i) (fun z ↦ f (i,z))
  refine ⟨fun i ↦ if 0 ≤ w i then 1 else -1,?_,?_⟩
  · intro i
    dsimp only
    split <;> norm_num
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  change |w i| = (if 0 ≤ w i then 1 else -1)*w i
  split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (not_le.mp h)]

end

/-! ## Selecting a table of responses by a short label -/

section
variable {n r b : ℕ}
local notation "Graph" => Pairs n
local notation "Place" => Fin r
local notation "Layout" => Fin r × Fin b ↪ Fin n
local notation "X" => Draw r b
local notation "Bs" => Bits n
local notation "View" => Draw r b × Bits n → ℝ

theorem parse (f : Bs → ℝ) (hf : ∀ z, |f z| ≤ 1) :
    (∑ s : Bs, (probe s f)^2) ≤ 1 := by
  rw [NativeDiagonal.parseval]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _ : Bs, (1:ℝ)^2 := Finset.sum_le_sum fun z _ ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf z) _
    _ = _ := by simp

variable [NeZero b] {J : Type} [Fintype J] (key : Draw r b → Bits n)

theorem select (k : ℕ) (a : X → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (f : View) (hf : ∀ i, |f i| ≤ 1) (tag : X → J)
    (hi : Function.Injective key)
    (hh : ∀ i j, tag i = tag j → ∀ z, f (i,z) = f (j,z))
    (hc : Fintype.card J * 2^(2*k) ≤ b^r) :
    |form key a f| ≤ (1/2:ℝ)^k := by
  have hs (v : J) : ∃ i : X, ∀ j, tag j = v → tag i = tag j := by
    by_cases h : ∃ i, tag i = v
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun j hj ↦ hi.trans hj.symm⟩
    exact ⟨Classical.arbitrary _,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
  choose t ht using hs
  have he := LocalReserve.selection k tag
    (fun v i ↦ probe (key i) (fun z ↦ f (t v,z)))
    (fun v ↦ LocalReserve.unit _ (parse (fun z ↦ f (t v,z)) (fun _ ↦ hf _)) key hi)
    (by rw [BlockChoice.volume]; exact hc)
  refine (abs_form key a f ha).trans (le_of_eq_of_le ?_ he)
  refine Finset.expect_congr rfl fun i _ ↦ ?_
  simp only [hh (t (tag i)) i (ht _ _ rfl)]

def Fits (k r b c count : ℕ) :=
  count * (b^c * 2) * 2^(2*k) ≤ b^r

def packet (U : Finset Place) (T : Graph) (e : Layout) (tag : X → J) (i : X) :
    J × (↥U → Fin b) × Bool :=
  (tag i,fun u ↦ i u.val,decide (T ⊆ active (support e i)))

theorem card {k c : ℕ} (hs : Fits k r b c (Fintype.card J))
    {U : Finset Place} (hu : U.card ≤ c) :
    Fintype.card (J × (↥U → Fin b) × Bool) * 2^(2*k) ≤ b^r := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos b) hu)))).trans hs

end

/-! ## Diagonal Walsh energy with a bounded number of active reads -/

section
variable {n r b : ℕ}
local notation "Graph" => Pairs n
local notation "X" => Draw r b
local notation "Dom" => Draw r b × Bits n

variable [NeZero b] (e : Fin r × Fin b ↪ Fin n)
    {J : Type} [Fintype J] (key : Draw r b → Bits n) (tag : Draw r b → J)
    (G : Draw r b × Bits n → Pairs n → Pairs n) (f : Draw r b × Bits n → Pairs n → ℝ)

def Knows {Y : Type} (tag : X → J) (g : Dom → Y) :=
  ∀ i j : X, tag i = tag j → ∀ z, g (i,z) = g (j,z)

theorem restricted {c k : ℕ} (a : X → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (hi : Function.Injective key) (hG : Knows tag G) (hf : Knows tag f)
    (hu : ∀ p T, |f p T| ≤ 1)
    (hs : Fits k r b c (Fintype.card J)) (T : Graph) :
    Restricted (PairRecord.weighted (form key a) (coef e Prod.fst G f T))
      (links e Prod.fst G T) c ((1/2:ℝ)^k) := by
  intro U w hc hw
  refine select key k a ha (fun p ↦ coef e Prod.fst G f T p * w p)
    (PairRecord.local_unit _ _ _ _ _ hw (fun p ↦ hu p _)) (packet U T e tag)
    hi ?_ (card hs hc)
  intro i j hh z
  simp only [packet,Prod.mk.injEq] at hh
  refine PairRecord.local_eq e Prod.fst G f T hw (congrFun (hG i j hh.1 z) T)
    (congrFun (hf i j hh.1 z) T) ?_ ?_
  · intro u hup
    exact congrFun hh.2.1 ⟨u,hup⟩
  have he := hh.2.2
  simpa using he

theorem diagonal [NeZero r] {k h c d m j : ℕ} [NeZero h]
    (hi : Function.Injective key) (hG : Knows tag G) (hf : Knows tag f)
    (hu : ∀ p T, |f p T| ≤ 1) (hst : ∀ p, Stable (G p) (f p))
    (hs : Fits k r b c (Fintype.card J))
    (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m^2*h) (hb : h+m*j ≤ c) :
    (𝔼 i, |probe (key i) (fun z ↦
      trim d (active (support e i)) (G (i,z)) (f (i,z)))|) ≤
        PairRecord.price n d m j ((1/2:ℝ)^k) := by
  let F (p : Dom) := trim d (active (support e p.1)) (G p) (f p)
  obtain ⟨a,ha,he⟩ := dual key F
  refine he.le.trans ((le_abs_self _).trans ?_)
  exact PairRecord.tested e Prod.fst G f (bounded key a ha) hu hst
    (by positivity : 0 ≤ (1/2:ℝ)^k) hr hh hm hb
    (fun T _ ↦ restricted e key tag G f a ha hi hG hf hu hs T)

end

end FormalProof4FHE.LWE.GSWOneCircular.RecordEnergy
