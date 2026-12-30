import FormalProof4FHE.LWE.GSWOneCircularReorderCircuit

/-! # Pointwise expansions of Boolean formulas with shared inputs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OnePass
open Finset
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

section

variable {L X : Type}
local notation "Term" => (L → Bool) → Bool
local notation "Labels" => Finset L
local notation "Sig" => X → Bool

/-! ## Distinct inputs of a formula -/

/-- Formulas whose leaves are pairwise distinct labels and constants.
The input labels need not be independent as functions of the underlying key. -/
inductive Once : Labels → (Term) → Prop where
  | const (b : Bool) : Once ∅ (fun _ ↦ b)
  | atom (i : L) : Once {i} (fun a ↦ a i)
  | gate {U V : Labels} {f g : Term} (hf : Once U f) (hg : Once V g)
      (hd : Disjoint U V) (p : Bool → Bool → Bool) :
      Once (U ∪ V) (fun a ↦ p (f a) (g a))

theorem Once.agree {U : Labels} {f : Term} (h : Once U f) {a b : L → Bool}
    (hab : ∀ i ∈ U, a i = b i) : f a = f b := by
  induction h with
  | const => rfl
  | atom i => exact hab _ (mem_singleton_self _)
  | gate _ _ _ p hf hg =>
    exact congrArg₂ p (hf (fun i hi ↦ hab i (mem_union_left _ hi)))
      (hg (fun i hi ↦ hab i (mem_union_right _ hi)))

noncomputable def plug (f : Term) (i : L) (g : Term) : Term :=
  fun a ↦ f (Function.update a i (g a))

theorem Once.absent {U : Labels} {f : Term} (h : Once U f) {i : L} (hi : i ∉ U)
    (g : Term) : plug f i g = f := by
  funext a
  exact h.agree fun x hx ↦ Function.update_of_ne (by rintro rfl; contradiction) _ _

theorem Once.inside {U : Labels} {f : Term} (h : Once U f) {i : L}
    (b : Bool) : Once (U.erase i) (plug f i (fun _ ↦ b)) := by
  unfold plug
  induction h with
  | const c => simpa only [erase_empty] using (Once.const (L := L) c)
  | atom x =>
    by_cases he : x = i
    · subst x
      simpa using (Once.const (L := L) b)
    simpa [he,Ne.symm he] using Once.atom x
  | @gate U V f g hf hg hd p h₁ h₂ =>
    rw [erase_union_distrib]
    exact h₁.gate h₂ (hd.mono (erase_subset _ _) (erase_subset _ _)) p

/-! ## Substitution without a shared input -/

theorem Once.replace {U V : Labels} {f g : Term} (hf : Once U f) (hg : Once V g)
    {i : L} (hi : i ∈ U) (hd : Disjoint (U.erase i) V) :
    Once (U.erase i ∪ V) (plug f i g) := by
  induction hf with
  | const => simp at hi
  | atom x =>
    obtain rfl := mem_singleton.mp hi
    unfold plug
    simpa using hg
  | @gate A B a b ha hb h p hA hB =>
    rw [erase_union_distrib] at hd ⊢
    obtain ⟨hl,hr⟩ := disjoint_union_left.mp hd
    change Once _ (fun x ↦ p (plug a i g x) (plug b i g x))
    rcases mem_union.mp hi with hi | hi
    · have hn : i ∉ B := fun hh ↦ disjoint_left.mp h hi hh
      rw [hb.absent hn,erase_eq_of_notMem hn,union_right_comm]
      rw [erase_eq_of_notMem hn] at hr
      exact (hA hi hl).gate hb (disjoint_union_left.mpr
        ⟨h.mono_left (erase_subset _ _),hr.symm⟩) p
    have hn : i ∉ A := fun hh ↦ disjoint_left.mp h hh hi
    rw [ha.absent hn,erase_eq_of_notMem hn,union_assoc]
    rw [erase_eq_of_notMem hn] at hl
    exact ha.gate (hB hi hr) (disjoint_union_right.mpr
      ⟨h.mono_right (erase_subset _ _),hl⟩) p

/-- The cost is the depth of binary branching, with a read-once test
at each leaf of the expansion. Child indicators sum pointwise. -/
inductive Expansion (σ : X → L → Bool) (U : Labels) : ℕ → (Sig) → Prop where
  | leaf {f : Term} (hf : Once U f) : Expansion σ U 0 (fun x ↦ f (σ x))
  | branch {a b f : Sig} {e : ℕ} (ha : Expansion σ U e a) (hb : Expansion σ U e b)
      (hf : ∀ x, (if f x then (1:ℝ) else 0) =
        (if a x then 1 else 0) + (if b x then 1 else 0)) : Expansion σ U (e+1) f
  | weaken {f : Sig} {e d : ℕ} (hf : Expansion σ U e f) (hd : e ≤ d) :
      Expansion σ U d f

theorem Expansion.chain {σ : X → L → Bool} {U V : Labels} {e d : ℕ} {f : Sig}
    (h : Expansion σ U e f) (k : ∀ g, Once U g → Expansion σ V d (fun x ↦ g (σ x))) :
    Expansion σ V (e+d) f := by
  induction h with
  | leaf hf => rw [zero_add]; exact k _ hf
  | branch _ _ hf ha hb =>
    rw [Nat.succ_add]
    exact .branch ha hb hf
  | weaken _ hn hh => exact hh.weaken (Nat.add_le_add_right hn d)

theorem Expansion.select {σ : X → L → Bool} {U : Labels} {e : ℕ} {f : Sig}
    (h : Expansion σ U e f) {i : L} (hi : i ∉ U) (b : Bool) :
    Expansion σ (insert i U) e (fun x ↦ decide (σ x i = b) && f x) := by
  induction h with
  | leaf hf =>
    rw [← singleton_union]
    exact .leaf ((Once.atom i).gate hf (by simp [hi]) (fun c a ↦ decide (c = b) && a))
  | branch _ _ hf ha hb =>
    refine .branch ha hb fun x ↦ ?_
    by_cases he : σ x i = b <;> simp [he,hf x]
  | weaken _ hn hh => exact hh.weaken hn

/-! ## Charging the exact number of shared labels -/

theorem plug_fixed {i j : L} (h : j ≠ i) (f g : Term) (a : L → Bool)
    {v : Bool} (hv : a j = v) :
    plug (plug f j (fun _ ↦ v)) i (plug g j (fun _ ↦ v)) a = plug f i g a := by
  subst v
  simp only [plug,Function.update_eq_self]
  rw [Function.update_comm (Ne.symm h),Function.update_eq_self]

theorem expand (σ : X → L → Bool) {U V : Labels} {f g : Term} (hf : Once U f)
    (hg : Once V g) {i : L} (hi : i ∈ U) {e : ℕ} (he : (U.erase i ∩ V).card ≤ e) :
    Expansion σ (U.erase i ∪ V) e (fun x ↦ plug f i g (σ x)) := by
  induction e generalizing U V f g with
  | zero =>
    have hd := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    exact .leaf (hf.replace hg hi hd)
  | succ e ih =>
    by_cases hd : Disjoint (U.erase i) V
    · exact (Expansion.leaf (hf.replace hg hi hd)).weaken (Nat.zero_le _)
    obtain ⟨j,hj,hv⟩ := not_disjoint_iff.mp hd
    have hn := (mem_erase.mp hj).1
    have hu : i ∈ U.erase j := mem_erase.mpr ⟨hn.symm,hi⟩
    have hcard : ((U.erase j).erase i ∩ V.erase j).card ≤ e := by
      rw [erase_right_comm]
      have heq : (U.erase i).erase j ∩ V.erase j = (U.erase i ∩ V).erase j := by
        ext a
        simp only [mem_erase,mem_inter]
        tauto
      rw [heq]
      have := card_erase_add_one (mem_inter.mpr ⟨hj,hv⟩)
      omega
    have hs (b : Bool) := (ih (hf.inside (i := j) b) (hg.inside (i := j) b) hu hcard).select
      (i := j) (by simp [hn]) b
    rw [erase_right_comm,← erase_union_distrib,insert_erase (mem_union_left V hj)] at hs
    refine Expansion.branch (hs false) (hs true) (fun x ↦ ?_)
    cases hb : σ x j <;> simp [plug_fixed hn f g (σ x) hb]

theorem Expansion.agree {σ : X → L → Bool} {U : Labels} {e : ℕ} {f : Sig}
    (h : Expansion σ U e f) {x y : X} (he : ∀ i ∈ U, σ x i = σ y i) : f x = f y := by
  induction h with
  | leaf hf => exact hf.agree he
  | @branch _ _ g _ _ _ hf ha hb =>
    have hh := hf x
    rw [ha,hb,← hf y] at hh
    cases hx : g x <;> cases hy : g y <;> simp [hx,hy] at hh ⊢
  | weaken _ _ ih => exact ih

theorem Expansion.estimate {σ : X → L → Bool} {U : Labels} {e : ℕ} {f : Sig}
    (h : Expansion σ U e f) (cost : (Sig) → ℝ) {ε : ℝ} (hp : 0 ≤ ε)
    (leaf : ∀ t, Once U t → cost (fun x ↦ t (σ x)) ≤ ε)
    (step : ∀ a b c, (∀ x, (if c x then (1:ℝ) else 0) =
      (if a x then 1 else 0) + (if b x then 1 else 0)) → cost c ≤ cost a + cost b) :
    cost f ≤ 2^e*ε := by
  induction h with
  | leaf ht => simpa using leaf _ ht
  | branch _ _ hf ha hb =>
    exact (step _ _ _ hf).trans ((add_le_add ha hb).trans_eq (by rw [pow_succ]; ring))
  | weaken _ hn ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hp)

end

end FormalProof4FHE.LWE.GSWOneCircular.OnePass
