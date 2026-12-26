module
public import FormalProof4FHE.TFHE.PBSFringeWideACLoop
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FringeWide
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Slope (heavy)
set_option exponentiation.threshold 40000

/-!
# Tight quality, `r`-fold truncation (`r = 4, 5, 6`), upward stratification, and AC subset sum

Proves:
1. `WideQuality` (`light_tight`, `Fine4G`, `Fine5`, `Fine6G`), `WideReady`, `availableWide`,
   `preparedWide`, `budgetWide`, `paddingWide`, `count_badWide`, `rankWide`.
2. Tight cutoff `thickWide`, `normal_tight` (`≤ (1117/1600) * (2^21 / 2^t)`), and `abnormalWide`.
3. Generic `r`-fold exposure + truncation `exposeK_truncateK` (`≤ (2^(t+1))^r * areaK r x x' (-B)`).
4. Step-1 upward stratification `stratifiedK` (`K_4 = 21187`, `K_5 = 28870`, `K_6 = 40743`).
5. `chargeAC`: sum over all `u ⊆ high s a` with `(u.erase (a, a)).card ≥ 4` is `≤ 1 / 2^k`
   whenever `w + 2*d + 3*i + 2*k ≤ 3269`, `w + 2*d + 4*i + 2*k ≤ 3350`, `w + 2*d + 5*i + 2*k ≤ 3432`.
-/

/-! ## Section 1: `WideQuality`, `WideReady`, `availableWide`, and `rankWide` -/

structure WideQuality {α : Type} [Fintype α] (F : RingTape → α → Space) : Prop where
  light_tight : (𝔼 R, Smooth.norm2 (F R)) ≤ 1117 / 100
  fine4 : Fine4G F
  fine5 : Fine5 F
  fine6 : Fine6G F

theorem wideQuality_sample (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    WideQuality (sample s t r i) :=
  ⟨light_tight s t r i, Fine4G_sample s t r i, Fine5_sample s t r i, Fine6G_sample s t r i⟩

theorem wideQuality_id : WideQuality (fun _ => (id : Space → Space)) :=
  ⟨uniform_light_tight, Fine4G_id, Fine5_id, Fine6G_id⟩

def WideReady {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (a : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : Cell → RingTape → α → Space),
    Seam.offers v a F ∧ (∀ i, Rectangle.Light (F i)) ∧ (∀ i, Narrow.Quality (F i)) ∧
      (∀ i, WideQuality (F i))

theorem WideReady.toReady {ρ : Type} [Fintype ρ] {v : Exposure.Trace ρ} {a : ℕ}
    (h : WideReady v a) : Seam.ready v a := by
  obtain ⟨α, hα, hn, F, hf, hL, hq, _⟩ := h
  exact ⟨α, hα, hn, F, hf, hL, hq⟩

def preparedWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (s : Finset Op) : Prop :=
  ∀ p ∈ s, WideReady v p.1 ∧ WideReady v p.2

theorem preparedWide_inherit {ρ : Type} [Fintype ρ] {v : Exposure.Trace ρ} {s w : Finset Op}
    (h : preparedWide v s) (hw : w ⊆ s) : preparedWide v w :=
  fun e he => h e (hw he)

def budgetWide (s : Finset Op) (b : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [Nonempty σ] (w : Exposure.Trace σ),
    preparedWide w s → Grouped.cost w s ≤ b

section TraceWide
variable {n : ℕ} (bits : Fin (n + 1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n + 1) → Word) (r : RowWords)

theorem primaryWide (a : ℕ) (ha : a < n + 1) :
    WideReady (Chronology.trace bits k t e r []) a := by
  let v := Chronology.trace bits k t e r []
  let j : Fin (n + 1) := ⟨a, ha⟩
  refine ⟨Space, inferInstance, inferInstance, fun _ _ => id, ?_,
    fun _ => Rectangle.primary, fun _ => Narrow.input, fun _ => wideQuality_id⟩
  intro R P hp
  let π := fun x => Equiv.addRight (Chronology.adjust j x)
  let Q (z) := v.ok R z a ∧ P z (v.get R z a)
  have he (x : Space) : (𝔼 z, flag (Q (π x z))) = 𝔼 z, flag (Q z) :=
    Fintype.expect_equiv (π x) _ _ fun _ => rfl
  have hh : (𝔼 z, 𝔼 x, flag (Q (π x z))) = 𝔼 z, flag (Q z) := by
    rw [Finset.expect_comm]
    simp only [he, Fintype.expect_const]
  change (𝔼 z, flag (Q z)) ≤
    (1 / 8) * ∑ _i : Cell, 𝔼 z, 𝔼 x, flag (v.ok R z a ∧ P z x)
  rw [← hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left (Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _) (by norm_num))
  refine Finset.expect_le_expect fun z _ => ?_
  let f := fun x => flag (v.ok R z a ∧ P z x)
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addLeft (v.get R z a))
    (fun x => f (v.get R z a + x)) f (fun _ => rfl)).le
  refine Finset.expect_le_expect fun x _ => monoFlag ?_
  intro h
  have hx : v.get R (π x z) a = v.get R z a + x :=
    Chronology.vary bits k t e r R z j x
  refine ⟨trivial, ?_⟩
  rw [← hx]
  exact hp _ _ _ (Chronology.unaffected bits k t e r R z j x) h.2

theorem inheritedWide (p : Op) (os : List Op) (a : ℕ) (h : a < n + 1 + os.length)
    (ha : WideReady (Chronology.trace bits k t e r os) a) :
    WideReady (Chronology.trace bits k t e r (p :: os)) a := by
  obtain ⟨α, hα, hn, F, hf, hL, hq, hw⟩ := ha
  refine ⟨α, hα, hn, F, ?_, hL, hq, hw⟩
  intro R P hp
  simp only [Chronology.get_old bits k t e r p os R _ a h,
    Chronology.ok_old bits k t e r p os R _ a h]
  refine hf R P ?_
  intro z z' x h₀
  apply hp
  intro j hj
  rw [Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h),
      Chronology.get_old _ _ _ _ _ _ _ _ _ j (hj.trans h)]
  exact h₀ j hj

theorem gateWide (os : List Op) (p : Op) :
    WideReady (Chronology.trace bits k t e r (p :: os)) (n + 1 + os.length) := by
  refine ⟨Vector, inferInstance, inferInstance, sample (secret k) t r, ?_,
    Rectangle.boot _ _ _, Narrow.output _ _ _, wideQuality_sample _ _ _⟩
  intro R
  let s := secret k
  let input := fun z : Chronology.Masks n => Circuit.inputs bits k (z.1, e)
  let w := fun z : Chronology.Masks n => (R, z.2, r)
  refine Seam.expose _ _ s t r R
    (Chronology.perm bits k t e r R os p)
    (fun z => Fiber.seen s t (input z) os p (w z))
    (fun z => Seam.base s t (input z) os p (w z)) ?_
  intro z u h
  obtain ⟨he, hp⟩ := Chronology.turn_preserves s t (input z) (w z) (n + 1) os p u h
  refine ⟨he, fun j hj => congrArg Smooth.suffix (Chronology.fixed s t (input z) (w z) _ os p u j hj), ?_⟩
  change Smooth.suffix (Chronology.wire s t (input z) (Fiber.turn s t (input z) os p (w z) u)
    (n + 1) (p :: os) (n + 1 + os.length)) = _
  rw [Chronology.newest]
  exact congrArg Smooth.suffix (Seam.shifted s t (input z) os p (w z) u hp)

theorem availableWide (os : List Op) (a : ℕ) (ha : a < n + 1 + os.length) :
    WideReady (Chronology.trace bits k t e r os) a := by
  induction os with
  | nil => exact primaryWide bits k t e r a ha
  | cons o os ih =>
    rw [List.length_cons] at ha
    by_cases h : a < n + 1 + os.length
    · exact inheritedWide bits k t e r o os a h (ih h)
    rw [show a = n + 1 + os.length by omega]
    exact gateWide bits k t e r os o
end TraceWide

theorem paddingWide {m : ℕ} {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (s : Finset Op) (hs : orderedEdges s)
    (hl : ∀ p ∈ s, p.1 < m) (h : ∀ i < m, WideReady v i) {b : ℝ} (hc : budgetWide s b) :
    (𝔼 S, 𝔼 z, flag (Padded.witnessed v S s z)) ≤ b := by
  choose β hf hn G hg using fun i : Fin m => h i i.isLt
  let _ : ∀ i, Fintype (β i) := hf
  let _ : ∀ i, Nonempty (β i) := hn
  have ha (i : Fin m) : WideReady (Padded.fill v (Fringe.unused G)) i :=
    ⟨β i, hf i, hn i, G i, Fringe.all v G i (hg i).1, (hg i).2⟩
  have hw : preparedWide (Padded.fill v (Fringe.unused G)) s := fun e he =>
    ⟨ha ⟨_, hl _ he⟩, ha ⟨_, (hs e he).trans_lt (hl _ he)⟩⟩
  refine le_trans ?_ (hc (Padded.fill v (Fringe.unused G)) hw)
  apply Finset.expect_le_expect
  intro S _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  exact Finset.expect_le_expect fun z _ => monoFlag (Padded.include_witness v (Fringe.unused G) S s hs hl x z)

theorem count_badWide {n : ℕ} (bits : Fin (n + 1) → Bool) (k : Secret) (t : Twiddles)
    (e : Fin (n + 1) → Word) (r : RowWords) (os : List Op)
    (h : (Chronology.graph n os).Nodup) {b : ℝ} (hc : budgetWide (List.toFinset (Chronology.graph n os)) b) :
    (𝔼 R, 𝔼 z : Chronology.Masks n, flag (Fiber.broke bits t os (k, (z.1, e), R, z.2, r))) ≤ b := by
  have hh (p) (hp : p ∈ List.toFinset (Chronology.graph n os)) :=
    Chronology.graph_ok n os p (List.mem_toFinset.mp hp)
  refine le_trans ?_ (paddingWide (m := n + 1 + os.length) (Chronology.trace bits k t e r os)
    (List.toFinset (Chronology.graph n os)) (fun p hp => (hh p hp).1)
    (fun p hp => (Nat.lt_succ_self _).trans (hh p hp).2)
    (availableWide bits k t e r os) hc)
  exact Finset.expect_le_expect fun R _ =>
    Finset.expect_le_expect fun z _ => monoFlag (Padded.detect bits k t e r os h R z)

theorem rankWide (t : Twiddles) {n : ℕ} (bits : Fin (n + 1) → Bool) (rows : RowLaws stock)
    (os : List Op) (h : (Chronology.graph n os).Nodup) {b : ℝ} (hb : 0 ≤ b)
    (hc : budgetWide (List.toFinset (Chronology.graph n os)) b) :
    (stockLaw rows (n + 1)).real (Set.ofPred (Fiber.broke bits t os)) ≤ b := by
  apply Gates.average _ _ hb
  intro k
  rw [← (Layer.reordered rows (n + 1)).measureReal_eq (p := fun z => Fiber.broke bits t os (k, z))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ hb
  rintro ⟨e, r⟩
  rw [uniform_mean, ← Finset.univ_product_univ, Finset.expect_product]
  have hu := count_badWide bits k t e r os h hc
  simp only [Chronology.Masks, ← Finset.univ_product_univ, Finset.expect_product] at hu ⊢
  rw [Finset.expect_comm] at hu
  exact hu

/-! ## Section 2: Tight cutoff `thickWide`, `normal_tight`, and `abnormalWide` -/

def sourceWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (b t : ℕ) (P : RingTape → Space → Prop) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (J : Cell → RingTape → σ → Space),
    Seam.offers v b J ∧ (∀ i, WideQuality (J i)) ∧ P = heavy J (t + 3)

theorem exist_sourceWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (b t : ℕ) (h : WideReady v b) :
    ∃ P, sourceWide v b t P := by
  obtain ⟨σ, fi, ne, J, hj, _, _, hw⟩ := h
  exact ⟨_, σ, fi, ne, J, hj, hw, rfl⟩

open scoped Classical in
def thickWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (b t : ℕ) : RingTape → Space → Prop :=
  if h : WideReady v b then (exist_sourceWide v b t h).choose else fun _ _ => False

theorem chosenWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (b t : ℕ) (h : WideReady v b) :
    sourceWide v b t (thickWide v b t) := by
  rw [thickWide, dite_eq_left h]
  exact (exist_sourceWide v b t h).choose_spec

private theorem unusual_tight {β : Type} [Fintype β] (G : Cell → RingTape → β → Space)
    (t : ℕ) (h : ∀ i, (𝔼 R, Smooth.norm2 (G i R)) ≤ 1117 / 100) :
    (𝔼 R, ∑ i, 𝔼 y, flag (heavy G t R (G i R y))) ≤ (1117 / 100 : ℝ) * (2 ^ 23 / 2 ^ t) := by
  have hmom : (𝔼 R, 𝔼 y, Slope.mixture G R y ^ 2) ≤ (1117 / 100 : ℝ) * 2 ^ 22 := by
    refine (Finset.expect_le_expect fun R _ =>
      Finset.expect_le_expect fun y _ => Slope.moment_point G R y).trans ?_
    simp only [← Finset.mul_expect, Finset.expect_sum_comm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by norm_num : (0 : ℝ) ≤ 2048)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; norm_num
  refine (Finset.expect_le_expect fun R _ => Slope.outside G t R).trans ?_
  rw [mul_div_assoc', le_div_iff₀ (by positivity), ← Finset.mul_expect, mul_assoc,
      mul_comm _ ((2 : ℝ) ^ t), Finset.mul_expect]
  have hq : (𝔼 R, 2 ^ t * 𝔼 v, Slope.mixture G R v * flag (Slope.spike G t R v)) ≤
      (1117 / 100 : ℝ) * 2 ^ 22 := by
    refine le_trans ?_ hmom
    refine Finset.expect_le_expect fun R _ => ?_
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun v _ => Slope.quadratic G t R v
  refine (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  linarith

theorem normal_tight {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (b t : ℕ)
    (h : WideReady v b) :
    (𝔼 R, 𝔼 z, flag (v.ok R z b ∧ thickWide v b t R (v.get R z b))) ≤
      (1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ t) := by
  obtain ⟨σ, _, _, J, hj, hw, he⟩ := chosenWide v b t h
  rw [he]
  have hu := unusual_tight J (t + 3) (fun i => (hw i).light_tight)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans ?_)
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun R _ => ?_
    refine (hj R (fun _ y => heavy J (t + 3) R y) (fun _ _ _ _ h => h)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ => Finset.expect_le Finset.univ_nonempty fun z _ => ?_
    exact Finset.expect_le_expect fun _ _ => monoFlag And.right
  · rw [pow_add]; ring_nf; exact le_rfl

def regularWide {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a l : ℕ)
    (R : RingTape) (z : ρ) : Prop :=
  ∀ e ∈ s, e.2 < a → ¬thickWide v e.2 l R (v.get R z e.2)

theorem abnormalWide {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
    (s : Finset Op) (a l : ℕ) (hv : preparedWide v s) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ ¬regularWide v (Grouped.high s a) a l R z)) ≤
      (Grouped.high s a).card * ((1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ l)) := by
  let I := Grouped.high s a
  let P := fun (e : ↥I) R z => v.ok R z e.val.2 ∧ thickWide v e.val.2 l R (v.get R z e.val.2)
  have he (e : ↥I) : (𝔼 R, 𝔼 z, flag (P e R z)) ≤ (1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ l) :=
    normal_tight v _ _ (hv e.val (Finset.mem_filter.mp e.property).1).2
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ e, flag (P e R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    rintro ⟨hp, hn⟩
    by_contra h
    exact hn fun e he ha he' => h ⟨⟨e, he⟩, v.earlier R z a _ ha hp, he'⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun e _ => he e).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-! ## Section 3: Generic `r`-fold exposure + truncation (`r = 4, 5, 6`) -/

/-- `r`-fold exposure + truncation along strictly decreasing ready vertices `bs : Fin r → ℕ` (`r ≥ 1`). -/
theorem exposeK_truncateK {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (t : ℕ) (R : RingTape) :
    ∀ (r : ℕ) (bs : Fin (r + 1) → ℕ),
      (∀ i j : Fin (r + 1), i < j → bs j < bs i) →
      (∀ j : Fin (r + 1), WideReady v (bs j)) →
      ∀ (P : ρ → (Fin (r + 1) → Space) → Prop),
        (∀ z z' y, (∀ m < bs ⟨r, Nat.lt_succ_self r⟩, v.get R z m = v.get R z' m) → P z y → P z' y) →
        (𝔼 z, flag (v.ok R z (bs 0) ∧
          (∀ j : Fin (r + 1), ¬thickWide v (bs j) t R (v.get R z (bs j))) ∧
          P z (fun j => v.get R z (bs j)))) ≤
        (2 ^ (t + 1)) ^ (r + 1) * (𝔼 z, 𝔼 u : Fin (r + 1) → Space, flag (liftedK (r + 1) (P z) u))
  | 0, bs, _, hready, P, hp => by
    obtain ⟨σ, _, _, J0, hj0, _, he0⟩ := chosenWide v (bs 0) t (hready 0)
    let Q0 : ρ → Space → Prop := fun z y0 => ¬thickWide v (bs 0) t R y0 ∧ P z (fun _ => y0)
    have hq0 : ∀ z z' y0, (∀ m < bs 0, v.get R z m = v.get R z' m) → Q0 z y0 → Q0 z' y0 := by
      intro z z' y0 hlt ⟨hth, hP⟩
      exact ⟨hth, hp z z' _ hlt hP⟩
    have h1 : (𝔼 z, flag (v.ok R z (bs 0) ∧
          (∀ j : Fin 1, ¬thickWide v (bs j) t R (v.get R z (bs j))) ∧
          P z (fun j => v.get R z (bs j)))) ≤
        𝔼 z, flag (v.ok R z (bs 0) ∧ Q0 z (v.get R z (bs 0))) :=
      Finset.expect_le_expect fun z _ => monoFlag fun ⟨hok, hall, hP⟩ =>
        ⟨hok, hall 0, by convert hP using 1; funext j; fin_cases j; rfl⟩
    refine h1.trans ((hj0 R Q0 hq0).trans ?_)
    have hsw : (∑ i : Cell, 𝔼 z, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u))) =
        𝔼 z, ∑ i : Cell, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u)) := by
      rw [Finset.expect_sum_comm]
    rw [hsw, Finset.mul_expect]
    have htrunc : ∀ z, (∑ i : Cell, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u))) ≤
        2 ^ (t + 3 + 1) * 𝔼 v0 : Space, flag (Slope.image (fun y0 => P z (fun _ => y0)) v0) := by
      intro z
      refine (Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ => monoFlag fun h => ?_).trans
        (Slope.truncate J0 (t + 3) R (fun y0 => P z (fun _ => y0)))
      rw [← he0]; exact h.2
    refine (Finset.expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (htrunc z) (by norm_num)).trans ?_
    have hpow : (1 / 8 : ℝ) * 2 ^ (t + 3 + 1) = (2 ^ (t + 1)) ^ 1 := by
      simp only [pow_add, pow_one]; ring
    simp_rw [← mul_assoc, hpow, ← Finset.mul_expect]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun z _ => ?_) (by positivity)
    let e1 : Space ≃ (Fin 1 → Space) :=
      { toFun := fun v0 _ => v0, invFun := fun u => u 0,
        left_inv := fun _ => rfl, right_inv := fun u => by funext j; fin_cases j; rfl }
    rw [Fintype.expect_equiv e1 (fun v0 => flag (Slope.image (fun y0 => P z (fun _ => y0)) v0))
      (fun u => flag (Slope.image (fun y0 => P z (fun _ => y0)) (u 0))) (fun _ => rfl)]
    refine Finset.expect_le_expect fun u _ => monoFlag ?_
    rintro ⟨a0, e0, hP, heq⟩
    exact ⟨fun _ => a0, fun _ => e0, hP, fun j => by fin_cases j; exact heq⟩
  | r + 1, bs, hdec, hready, P, hp => by
    obtain ⟨σ, _, _, J0, hj0, _, he0⟩ := chosenWide v (bs 0) t (hready 0)
    let bs' : Fin (r + 1) → ℕ := fun j => bs j.succ
    have hdec' : ∀ i j : Fin (r + 1), i < j → bs' j < bs' i := fun i j hij =>
      hdec i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hlt0 : ∀ j : Fin (r + 1), bs' j < bs 0 := fun j => hdec 0 j.succ (Fin.succ_pos j)
    have hmin_lt : bs ⟨r + 1, Nat.lt_succ_self _⟩ < bs 0 :=
      hdec 0 ⟨r + 1, Nat.lt_succ_self _⟩ (Fin.mk_lt_mk.mpr (Nat.succ_pos r))
    let Q0 : ρ → Space → Prop := fun z y0 =>
      ¬thickWide v (bs 0) t R y0 ∧
      (∀ j : Fin (r + 1), ¬thickWide v (bs' j) t R (v.get R z (bs' j))) ∧
      P z (Fin.cons y0 (fun j => v.get R z (bs' j)))
    have hq0 : ∀ z z' y0, (∀ m < bs 0, v.get R z m = v.get R z' m) → Q0 z y0 → Q0 z' y0 := by
      intro z z' y0 hlt ⟨hth0, hth', hP⟩
      have hget : (fun j => v.get R z (bs' j)) = (fun j => v.get R z' (bs' j)) :=
        funext fun j => hlt (bs' j) (hlt0 j)
      refine ⟨hth0, fun j => by rw [← hlt (bs' j) (hlt0 j)]; exact hth' j, ?_⟩
      rw [← hget]
      exact hp z z' _ (fun m hm => hlt m (lt_trans hm hmin_lt)) hP
    have h1 : (𝔼 z, flag (v.ok R z (bs 0) ∧
          (∀ j : Fin (r + 2), ¬thickWide v (bs j) t R (v.get R z (bs j))) ∧
          P z (fun j => v.get R z (bs j)))) ≤
        𝔼 z, flag (v.ok R z (bs 0) ∧ Q0 z (v.get R z (bs 0))) :=
      Finset.expect_le_expect fun z _ => monoFlag fun ⟨hok, hall, hP⟩ => by
        refine ⟨hok, hall 0, fun j => hall j.succ, ?_⟩
        convert hP using 1
        funext j; refine Fin.cases rfl (fun _ => rfl) j
    refine h1.trans ((hj0 R Q0 hq0).trans ?_)
    have hsw : (∑ i : Cell, 𝔼 z, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u))) =
        𝔼 z, ∑ i : Cell, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u)) := by
      rw [Finset.expect_sum_comm]
    rw [hsw, Finset.mul_expect]
    let P' (v0 : Space) (z : ρ) (y' : Fin (r + 1) → Space) : Prop :=
      ∃ a0 e0, P z (Fin.cons a0 y') ∧ a0 + widen e0 = v0
    have htrunc : ∀ z, (∑ i : Cell, 𝔼 u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u))) ≤
        2 ^ (t + 3 + 1) * 𝔼 v0 : Space,
          flag (v.ok R z (bs' 0) ∧
            (∀ j : Fin (r + 1), ¬thickWide v (bs' j) t R (v.get R z (bs' j))) ∧
            P' v0 z (fun j => v.get R z (bs' j))) := by
      intro z
      by_cases hguard : v.ok R z (bs 0) ∧ ∀ j : Fin (r + 1), ¬thickWide v (bs' j) t R (v.get R z (bs' j))
      · have hok' : v.ok R z (bs' 0) := v.earlier R z (bs 0) (bs' 0) (hlt0 0) hguard.1
        refine (Finset.sum_le_sum fun i _ => Finset.expect_le_expect fun u _ => monoFlag fun h => ?_).trans
          ((Slope.truncate J0 (t + 3) R (fun a0 => P z (Fin.cons a0 (fun j => v.get R z (bs' j))))).trans ?_)
        · rw [← he0]; exact ⟨h.2.1, h.2.2.2⟩
        · refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun v0 _ => monoFlag ?_) (by positivity)
          rintro ⟨a0, e0, hP, heq⟩
          exact ⟨hok', hguard.2, a0, e0, hP, heq⟩
      · have h0 : ∀ i u, flag (v.ok R z (bs 0) ∧ Q0 z (J0 i R u)) = 0 := fun i u =>
          flag_false fun h => hguard ⟨h.1, h.2.2.1⟩
        simp only [h0, Fintype.expect_const, Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (Finset.expect_nonneg fun _ _ => flag_nonneg _)
    refine (Finset.expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (htrunc z) (by norm_num)).trans ?_
    have hpow : (1 / 8 : ℝ) * 2 ^ (t + 3 + 1) = 2 ^ (t + 1) := by simp only [pow_add]; ring
    simp_rw [← mul_assoc, hpow, ← Finset.mul_expect]
    rw [Finset.expect_comm]
    have hih : ∀ v0 : Space,
        (𝔼 z, flag (v.ok R z (bs' 0) ∧
          (∀ j : Fin (r + 1), ¬thickWide v (bs' j) t R (v.get R z (bs' j))) ∧
          P' v0 z (fun j => v.get R z (bs' j)))) ≤
        (2 ^ (t + 1)) ^ (r + 1) * (𝔼 z, 𝔼 u' : Fin (r + 1) → Space, flag (liftedK (r + 1) (P' v0 z) u')) := by
      intro v0
      refine exposeK_truncateK v t R r bs' hdec' (fun j => hready j.succ) (P' v0) ?_
      intro z z' y' hlt ⟨a0, e0, hP, heq⟩
      exact ⟨a0, e0, hp z z' _ hlt hP, heq⟩
    refine (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun v0 _ => hih v0) (by positivity)).trans ?_
    rw [← Finset.mul_expect, ← mul_assoc, ← pow_succ', Finset.expect_comm]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun z _ => ?_) (by positivity)
    let eCons : Space × (Fin (r + 1) → Space) ≃ (Fin (r + 2) → Space) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, fun j => u j.succ)
        left_inv := fun ⟨v0, u'⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun u => funext fun j => Fin.cases rfl (fun _ => rfl) j }
    rw [← Finset.expect_product', Finset.univ_product_univ,
        Fintype.expect_equiv eCons
          (fun p => flag (liftedK (r + 1) (P' p.1 z) p.2))
          (fun u => flag (liftedK (r + 1) (P' (u 0) z) (fun j => u j.succ)))
          (fun _ => rfl)]
    refine Finset.expect_le_expect fun u _ => monoFlag ?_
    rintro ⟨a', e', ⟨a0, e0, hP, h0⟩, hrest⟩
    exact ⟨Fin.cons a0 a', Fin.cons e0 e', hP, fun j => Fin.cases h0 hrest j⟩

/-- Conditional probability at `a` with `r` distinct earlier neighbors `bs : Fin r → ℕ` below cutoff `t`. -/
def chanceK {ρ α : Type} [Fintype ρ] [Fintype α] (v : Exposure.Trace ρ)
    (a r : ℕ) (bs : Fin (r + 1) → ℕ) (t : ℕ) (s w : Finset Op) (F : RingTape → α → Space)
    (R : RingTape) (z : ρ) : ℝ :=
  𝔼 u, flag (v.ok R z a ∧ (∀ j : Fin (r + 1), ¬thickWide v (bs j) t R (v.get R z (bs j))) ∧
    applied s a (v.get R z) (F R u) ∈ Grouped.targets w (v.get R z))

/-- Helper: split `applied s a f x - applied s a f x'` along `r + 1` distinct earlier neighbors `bs`. -/
private theorem applied_diff_split {r : ℕ} (s : Finset Op) (a : ℕ) (bs : Fin (r + 1) → ℕ)
    (hdec : ∀ i j : Fin (r + 1), i < j → bs j < bs i)
    (hmem : ∀ j : Fin (r + 1), (a, bs j) ∈ s) (hlt : ∀ j : Fin (r + 1), bs j < a)
    (f : ℕ → Space) (x x' : Space) :
    let rem := s \ Finset.univ.image (fun j : Fin (r + 1) => (a, bs j))
    applied s a f x - applied s a f x' =
      (∑ j : Fin (r + 1), DoubleView.diff x x' (f (bs j))) + (applied rem a f x - applied rem a f x') := by
  intro rem
  let img : Finset Op := Finset.univ.image (fun j : Fin (r + 1) => (a, bs j))
  have hsub : img ⊆ s := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩; exact hmem j
  have hdisj : Disjoint img rem := Finset.disjoint_sdiff
  have hunion : img ∪ rem = s := Finset.union_sdiff_of_subset hsub
  have hinj : Function.Injective (fun j : Fin (r + 1) => (a, bs j)) := by
    intro j1 j2 heq
    have hbs : bs j1 = bs j2 := congrArg Prod.snd heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd hbs (ne_of_gt (hdec j1 j2 h1))
    · exact absurd hbs (ne_of_lt (hdec j2 j1 h2))
  have hsplit : ∀ y, applied s a f y = (∑ j : Fin (r + 1), label y (f (bs j))) + applied rem a f y := by
    intro y
    unfold applied edgesum
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h => hinj h)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : bs j ≠ a := ne_of_lt (hlt j)
    simp only [replaceAt, ↓reduceIte, hne]
  rw [hsplit x, hsplit x', add_sub_add_comm, ← Finset.sum_sub_distrib]
  rfl

private theorem applied_rem_stable {rem : Finset Op} {a bmin : ℕ}
    (hd : ∀ p ∈ rem, p.1 = a)
    (hrem : ∀ p ∈ rem, p.2 < bmin ∨ p.2 = a)
    {f g : ℕ → Space} (hfg : ∀ m < bmin, f m = g m) (x : Space) :
    applied rem a f x = applied rem a g x := by
  unfold applied edgesum
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p.1 = a := hd p hp
  rcases hrem p hp with hlt | heq
  · by_cases hpa : p.2 = a
    · simp only [replaceAt, hp1, hpa, ↓reduceIte]
    · simp only [replaceAt, hp1, hpa, ↓reduceIte, hfg p.2 hlt]
  · simp only [replaceAt, hp1, heq, ↓reduceIte]

/-- Extract the top `k` distinct elements `< a` from any `Finset Op` with `hd : ∀ p ∈ u, p.1 = a`
and `k ≤ (u.erase (a, a)).card`. -/
private theorem extract_topK : ∀ (k : ℕ) (u : Finset Op) (a : ℕ),
    orderedEdges u → (∀ p ∈ u, p.1 = a) → k + 1 ≤ (u.erase (a, a)).card →
    ∃ bs : Fin (k + 1) → ℕ,
      (∀ i j : Fin (k + 1), i < j → bs j < bs i) ∧
      (∀ j : Fin (k + 1), (a, bs j) ∈ u ∧ bs j < a) ∧
      (∀ p ∈ u \ Finset.univ.image (fun j : Fin (k + 1) => (a, bs j)),
        p.2 < bs ⟨k, Nat.lt_succ_self k⟩ ∨ p.2 = a)
  | 0, u, a, hu, hd, hcard => by
    have hne : (u.erase (a, a)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image (u.erase (a, a)) Prod.snd hne
    have hp0_mem : p0 ∈ u := Finset.mem_of_mem_erase hp0
    have hp0_ne : p0 ≠ (a, a) := (Finset.mem_erase.mp hp0).1
    have hp0_1 : p0.1 = a := hd p0 hp0_mem
    have hp0_lt : p0.2 < a := by
      have hle := hu p0 hp0_mem
      have hne2 : p0.2 ≠ a := fun h => hp0_ne (Prod.ext hp0_1 h)
      omega
    refine ⟨fun _ => p0.2, fun i j hij => by fin_cases i; fin_cases j; simp at hij,
      fun _ => ⟨by rwa [← hp0_1], hp0_lt⟩, ?_⟩
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpnot⟩
    by_cases hpa : p.2 = a
    · exact Or.inr hpa
    · left
      have hper : p ∈ u.erase (a, a) := Finset.mem_erase.mpr ⟨fun h => hpa (congrArg Prod.snd h), hpu⟩
      have hle := hmax p hper
      have hne2 : p.2 ≠ p0.2 := by
        intro heq
        apply hpnot
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Prod.ext (hd p hpu).symm heq.symm⟩
      dsimp only; omega
  | k + 1, u, a, hu, hd, hcard => by
    have hne : (u.erase (a, a)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0, hmax⟩ := Finset.exists_max_image (u.erase (a, a)) Prod.snd hne
    have hp0_mem : p0 ∈ u := Finset.mem_of_mem_erase hp0
    have hp0_ne : p0 ≠ (a, a) := (Finset.mem_erase.mp hp0).1
    have hp0_1 : p0.1 = a := hd p0 hp0_mem
    have hp0_lt : p0.2 < a := by
      have hle := hu p0 hp0_mem
      have hne2 : p0.2 ≠ a := fun h => hp0_ne (Prod.ext hp0_1 h)
      omega
    let u' := u.erase p0
    have hu'_card : k + 1 ≤ (u'.erase (a, a)).card := by
      have hcomm : u'.erase (a, a) = (u.erase (a, a)).erase p0 := Finset.erase_right_comm
      rw [hcomm, Finset.card_erase_of_mem hp0]; omega
    obtain ⟨bs', hdec', hmem', hrem'⟩ := extract_topK k u' a
      (fun p hp => hu p (Finset.mem_of_mem_erase hp))
      (fun p hp => hd p (Finset.mem_of_mem_erase hp)) hu'_card
    have hbs'_lt : ∀ j : Fin (k + 1), bs' j < p0.2 := by
      intro j
      have hmj := (hmem' j).1
      have hne_p0 : (a, bs' j) ≠ p0 := (Finset.mem_erase.mp hmj).1
      have hmem_u : (a, bs' j) ∈ u := Finset.mem_of_mem_erase hmj
      have hlt_a : bs' j < a := (hmem' j).2
      have hmem_er : (a, bs' j) ∈ u.erase (a, a) :=
        Finset.mem_erase.mpr ⟨fun h => (ne_of_lt hlt_a) (congrArg Prod.snd h), hmem_u⟩
      have hle := hmax (a, bs' j) hmem_er
      have hne2 : bs' j ≠ p0.2 := fun h => hne_p0 (Prod.ext hp0_1.symm h)
      dsimp only at hle; omega
    let bs : Fin (k + 2) → ℕ := Fin.cons p0.2 bs'
    refine ⟨bs, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun h => by simp at h) (fun j' _ => hbs'_lt j') j
      · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _)))
          (fun j' h => hdec' i' j' (Fin.succ_lt_succ_iff.mp h)) j
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact ⟨by rwa [← hp0_1], hp0_lt⟩
      · exact ⟨Finset.mem_of_mem_erase (hmem' j').1, (hmem' j').2⟩
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpu, hpnot⟩
      have hne_p0 : p ≠ p0 := by
        intro heq; subst heq
        apply hpnot
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Prod.ext hp0_1.symm rfl⟩
      have hpu' : p ∈ u' := Finset.mem_erase.mpr ⟨hne_p0, hpu⟩
      have hpnot' : p ∉ Finset.univ.image (fun j : Fin (k + 1) => (a, bs' j)) := by
        intro hmem_img
        rcases Finset.mem_image.mp hmem_img with ⟨j', _, rfl⟩
        exact hpnot (Finset.mem_image.mpr ⟨j'.succ, Finset.mem_univ _, rfl⟩)
      exact hrem' p (Finset.mem_sdiff.mpr ⟨hpu', hpnot'⟩)

/-! ## Section 4: Second moment, tail, and step-1 upward stratification (`r = 4, 5, 6`) -/

theorem secondK {ρ α : Type} [Fintype ρ] [Fintype α] [Nonempty α]
    (v : Exposure.Trace ρ) (a r : ℕ) (bs : Fin (r + 1) → ℕ) (t : ℕ) (s w : Finset Op)
    (F : RingTape → α → Space) (hb0 : bs 0 < a) :
    (𝔼 R, 𝔼 z, (chanceK v a r bs t s w F R z) ^ 2) ≤
      2 ^ w.card * 𝔼 R, 𝔼 z, 𝔼 u, 𝔼 j,
        flag (v.ok R z (bs 0) ∧ (∀ m : Fin (r + 1), ¬thickWide v (bs m) t R (v.get R z (bs m))) ∧
          applied s a (v.get R z) (F R u) = applied s a (v.get R z) (F R j)) := by
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun R _ => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun z _ => ?_
  unfold chanceK
  by_cases h : v.ok R z a ∧ ∀ m : Fin (r + 1), ¬thickWide v (bs m) t R (v.get R z (bs m))
  · simp only [h.1, h.2, v.earlier R z a (bs 0) hb0 h.1, not_false_eq_true, implies_true, true_and]
    refine (Grouped.many (Grouped.targets w (v.get R z)) (fun u => applied s a (v.get R z) (F R u))).trans ?_
    exact mul_le_mul_of_nonneg_right (Grouped.size _ _)
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)
  · have hh : ∀ P, ¬(v.ok R z a ∧ (∀ m : Fin (r + 1), ¬thickWide v (bs m) t R (v.get R z (bs m))) ∧ P) :=
      fun _ hu => h ⟨hu.1, hu.2.1⟩
    simp only [flag_false (hh _), Fintype.expect_const]
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity)
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem neighborsK {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
    (v : Exposure.Trace ρ) (a r : ℕ) (bs : Fin (r + 1) → ℕ) (t : ℕ) (s w : Finset Op)
    (F : RingTape → α → Space)
    (hd : ∀ p ∈ s, p.1 = a)
    (hdec : ∀ i j : Fin (r + 1), i < j → bs j < bs i)
    (hmem : ∀ j : Fin (r + 1), (a, bs j) ∈ s ∧ bs j < a)
    (hrem : ∀ p ∈ s \ Finset.univ.image (fun j : Fin (r + 1) => (a, bs j)),
      p.2 < bs ⟨r, Nat.lt_succ_self r⟩ ∨ p.2 = a)
    (hready : ∀ j : Fin (r + 1), WideReady v (bs j))
    {D : ℕ} (hfine : ∀ L : RingTape → α → α → Marks,
      (𝔼 R, 𝔼 u, 𝔼 j, areaK (r + 1) (F R u) (F R j) (L R u j)) ≤ 1 / 2 ^ D) :
    (𝔼 R, 𝔼 z, (chanceK v a r bs t s w F R z) ^ 2) ≤
      2 ^ w.card * ((2 ^ (t + 1)) ^ (r + 1) * (1 / 2 ^ D)) := by
  let rem := s \ Finset.univ.image (fun j : Fin (r + 1) => (a, bs j))
  have hhd_rem : ∀ p ∈ rem, p.1 = a := fun p hp => hd p (Finset.mem_sdiff.mp hp).1
  refine (secondK v a r bs t s w F (hmem 0).2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp : ∀ R : RingTape,
      (𝔼 z, 𝔼 u, 𝔼 j, flag (v.ok R z (bs 0) ∧
        (∀ m : Fin (r + 1), ¬thickWide v (bs m) t R (v.get R z (bs m))) ∧
        applied s a (v.get R z) (F R u) = applied s a (v.get R z) (F R j))) ≤
      (2 ^ (t + 1)) ^ (r + 1) * 𝔼 z, 𝔼 u, 𝔼 j,
        areaK (r + 1) (F R u) (F R j) (-(applied rem a (v.get R z) (F R u) - applied rem a (v.get R z) (F R j))) := by
    intro R
    rw [Exposure.reorder]
    have hsw : (𝔼 z, 𝔼 u, 𝔼 j, areaK (r + 1) (F R u) (F R j)
          (-(applied rem a (v.get R z) (F R u) - applied rem a (v.get R z) (F R j)))) =
        𝔼 u, 𝔼 j, 𝔼 z, areaK (r + 1) (F R u) (F R j)
          (-(applied rem a (v.get R z) (F R u) - applied rem a (v.get R z) (F R j))) := Exposure.reorder _
    rw [hsw, Finset.mul_expect]
    refine Finset.expect_le_expect fun u _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun j _ => ?_
    let P : ρ → (Fin (r + 1) → Space) → Prop := fun z y =>
      rectK (r + 1) (F R u) (F R j)
        (-(applied rem a (v.get R z) (F R u) - applied rem a (v.get R z) (F R j))) y
    have hmeas : ∀ z z' y, (∀ m < bs ⟨r, Nat.lt_succ_self r⟩, v.get R z m = v.get R z' m) →
        P z y → P z' y := by
      intro z z' y hlt hP
      unfold P at hP ⊢
      rw [← applied_rem_stable hhd_rem hrem hlt (F R u), ← applied_rem_stable hhd_rem hrem hlt (F R j)]
      exact hP
    have hle := exposeK_truncateK v t R r bs hdec hready P hmeas
    refine le_trans ?_ hle
    refine Finset.expect_le_expect fun z _ => monoFlag fun ⟨hok, hth, heq⟩ => ⟨hok, hth, ?_⟩
    unfold P rectK
    have hsp := applied_diff_split s a bs hdec (fun m => (hmem m).1) (fun m => (hmem m).2) (v.get R z) (F R u) (F R j)
    rw [heq, sub_self] at hsp
    exact eq_neg_of_add_eq_zero_left hsp.symm
  refine (Finset.expect_le_expect fun R _ => hexp R).trans ?_
  rw [← Finset.mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun z _ => ?_
  exact hfine (fun R u j => -(applied rem a (v.get R z) (F R u) - applied rem a (v.get R z) (F R j)))

def outsideK {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (a r : ℕ) (bs : Fin (r + 1) → ℕ)
    (t : ℕ) (R : RingTape) (z : ρ) : Prop :=
  v.ok R z a ∧ ¬∀ j : Fin (r + 1), ¬thickWide v (bs j) t R (v.get R z (bs j))

theorem tailK {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (a r : ℕ)
    (bs : Fin (r + 1) → ℕ) (t : ℕ) (hlt : ∀ j : Fin (r + 1), bs j < a)
    (hready : ∀ j : Fin (r + 1), WideReady v (bs j)) :
    (𝔼 R, 𝔼 z, flag (outsideK v a r bs t R z)) ≤
      ((r + 1 : ℕ) : ℝ) * ((1117 / 1600 : ℝ) * (2 ^ 21 / 2 ^ t)) := by
  let P (j : Fin (r + 1)) (R : RingTape) (z : ρ) : Prop :=
    v.ok R z (bs j) ∧ thickWide v (bs j) t R (v.get R z (bs j))
  refine le_trans (b := 𝔼 R, 𝔼 z, ∑ j : Fin (r + 1), flag (P j R z)) ?_ ?_
  · refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      le_trans (monoFlag ?_) (union_flags _)
    rintro ⟨hok, hnot⟩
    by_contra h
    exact hnot fun j hth => h ⟨j, v.earlier R z a (bs j) (hlt j) hok, hth⟩
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun j _ => normal_tight v (bs j) t (hready j)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem stepK {ρ α : Type} [Fintype ρ] [Fintype α] (v : Exposure.Trace ρ)
    (a r : ℕ) (bs : Fin (r + 1) → ℕ) (t : ℕ) (s w : Finset Op) (F : RingTape → α → Space)
    (R : RingTape) (z : ρ) :
    chanceK v a r bs (t + 1) s w F R z ≤
      chanceK v a r bs t s w F R z +
      flag (outsideK v a r bs t R z) * chanceK v a r bs (t + 1) s w F R z := by
  by_cases h : outsideK v a r bs t R z
  · rw [flag_true h, one_mul]
    exact le_add_of_nonneg_left (Finset.expect_nonneg fun _ _ => flag_nonneg _)
  · rw [flag_false h, zero_mul, add_zero]
    refine Finset.expect_le_expect fun u _ => monoFlag ?_
    rintro ⟨ha, _, hm⟩
    have hk : ∀ j : Fin (r + 1), ¬thickWide v (bs j) t R (v.get R z (bs j)) :=
      Classical.byContradiction fun hn => h ⟨ha, hn⟩
    exact ⟨ha, hk, hm⟩

/-- Generic step-1 upward stratification from `0` to `l` for `r + 1` neighbors (`r + 1 ∈ {4, 5, 6}`). -/
theorem stratifiedK {ρ α : Type} [Fintype ρ] [Nonempty ρ] [Fintype α] [Nonempty α]
    (v : Exposure.Trace ρ) (a r : ℕ) (bs : Fin (r + 1) → ℕ) (l : ℕ) (s w : Finset Op)
    (F : RingTape → α → Space)
    (hd : ∀ p ∈ s, p.1 = a)
    (hdec : ∀ i j : Fin (r + 1), i < j → bs j < bs i)
    (hmem : ∀ j : Fin (r + 1), (a, bs j) ∈ s ∧ bs j < a)
    (hrem : ∀ p ∈ s \ Finset.univ.image (fun j : Fin (r + 1) => (a, bs j)),
      p.2 < bs ⟨r, Nat.lt_succ_self r⟩ ∨ p.2 = a)
    (hready : ∀ j : Fin (r + 1), WideReady v (bs j))
    {D : ℕ} (hfine : ∀ L : RingTape → α → α → Marks,
      (𝔼 R, 𝔼 u, 𝔼 j, areaK (r + 1) (F R u) (F R j) (L R u j)) ≤ 1 / 2 ^ D)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK_base : Real.sqrt ((2 : ℝ) ^ (r + 1)) ≤ K)
    (hK_step : Real.sqrt (((r + 1 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * (r + 1))) ≤
      K * (Real.sqrt ((2 : ℝ) ^ r) - 1)) :
    (𝔼 R, 𝔼 z, chanceK v a r bs l s w F R z) ≤
      K * Real.sqrt ((2 : ℝ) ^ (w.card + r * l) / (2 : ℝ) ^ D) := by
  induction l with
  | zero =>
    have hnb := neighborsK v a r bs 0 s w F hd hdec hmem hrem hready hfine
    apply le_of_sq_le_sq _ (by positivity)
    refine (Smooth.square _).trans ?_
    refine (Finset.expect_le_expect fun R _ => Smooth.square (chanceK v a r bs 0 s w F R)).trans ?_
    refine hnb.trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.mul_zero, add_zero, zero_add, pow_one, mul_one_div]
    have hsq : (2 : ℝ) ^ (r + 1) ≤ K ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hK_base 2
      rwa [Real.sq_sqrt (by positivity)] at h
    calc (2 : ℝ) ^ w.card * ((2 : ℝ) ^ (r + 1) / (2 : ℝ) ^ D)
        = (2 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ w.card / (2 : ℝ) ^ D) := by ring
      _ ≤ K ^ 2 * ((2 : ℝ) ^ w.card / (2 : ℝ) ^ D) := mul_le_mul_of_nonneg_right hsq (by positivity)
  | succ t ih =>
    have hband : (𝔼 R, 𝔼 z, flag (outsideK v a r bs t R z) * chanceK v a r bs (t + 1) s w F R z) ≤
        Real.sqrt (((r + 1 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * (r + 1))) *
          Real.sqrt ((2 : ℝ) ^ (w.card + r * t) / (2 : ℝ) ^ D) := by
      apply le_of_sq_le_sq _ (by positivity)
      refine (Strata.restrict _ _).trans ?_
      have ht := tailK v a r bs t (fun j => (hmem j).2) hready
      have hn := neighborsK v a r bs (t + 1) s w F hd hdec hmem hrem hready hfine
      refine (mul_le_mul ht hn
        (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hpow_eq : ((2 : ℝ) ^ 21 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ w.card * (((2 : ℝ) ^ (t + 1 + 1)) ^ (r + 1) * (1 / (2 : ℝ) ^ D))) =
          (2 : ℝ) ^ (21 + 2 * (r + 1)) * ((2 : ℝ) ^ (w.card + r * t) / (2 : ℝ) ^ D) := by
        rw [← pow_mul, show (t + 1 + 1) * (r + 1) = (r * t + t) + 2 * (r + 1) by ring,
            pow_add (2 : ℝ) (r * t + t), pow_add (2 : ℝ) (r * t) t,
            pow_add (2 : ℝ) 21 (2 * (r + 1)), pow_add (2 : ℝ) w.card (r * t)]
        have hne : (2 : ℝ) ^ t ≠ 0 := by positivity
        field_simp
      rw [mul_assoc (((r + 1 : ℕ) : ℝ)), mul_assoc (1117 / 1600 : ℝ), hpow_eq]; ring_nf; exact le_rfl
    have hstep : (𝔼 R, 𝔼 z, chanceK v a r bs (t + 1) s w F R z) ≤
        𝔼 R, 𝔼 z, (chanceK v a r bs t s w F R z +
          flag (outsideK v a r bs t R z) * chanceK v a r bs (t + 1) s w F R z) :=
      Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
        stepK v a r bs t s w F R z
    simp only [Finset.expect_add_distrib] at hstep
    refine hstep.trans ((add_le_add ih hband).trans ?_)
    rw [← add_mul]
    have hK_add : K + Real.sqrt (((r + 1 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * (r + 1))) ≤
        K * Real.sqrt ((2 : ℝ) ^ r) := by linarith
    refine (mul_le_mul_of_nonneg_right hK_add (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), mul_div_assoc', ← pow_add,
        show r + (w.card + r * t) = w.card + r * (t + 1) by ring]

/-! ## Section 5: Binomial bound `C(n, 4) ≤ (35/128) * 2^n` and `chargeAC` -/

private theorem choose4_le (n : ℕ) : ((Nat.choose n 4 : ℕ) : ℝ) ≤ (35 / 128 : ℝ) * (2 : ℝ) ^ n := by
  have hnat : 128 * Nat.choose n 4 ≤ 35 * 2 ^ n := by
    induction n with
    | zero => decide
    | succ m ih =>
      by_cases hm : m < 7
      · interval_cases m <;> decide
      · have hratio : (m - 3) * Nat.choose (m + 1) 4 = (m + 1) * Nat.choose m 4 := by
          have h1 : Nat.choose (m + 1) 4 = Nat.choose m 3 + Nat.choose m 4 := Nat.choose_succ_succ m 3
          have h2 : Nat.choose m 4 * 4 = Nat.choose m 3 * (m - 3) := Nat.choose_succ_right_eq m 3
          have hm4 : (m - 3) + 4 = m + 1 := by omega
          calc (m - 3) * Nat.choose (m + 1) 4
              = Nat.choose m 3 * (m - 3) + (m - 3) * Nat.choose m 4 := by rw [h1]; ring
            _ = Nat.choose m 4 * 4 + (m - 3) * Nat.choose m 4 := by rw [h2]
            _ = ((m - 3) + 4) * Nat.choose m 4 := by ring
            _ = (m + 1) * Nat.choose m 4 := by rw [hm4]
        have hle2 : Nat.choose (m + 1) 4 ≤ 2 * Nat.choose m 4 := by
          have hpos : 0 < m - 3 := by omega
          apply Nat.le_of_mul_le_mul_left _ hpos
          have h2m : m + 1 ≤ 2 * (m - 3) := by omega
          nlinarith
        rw [pow_succ']
        nlinarith
  have hcast : (128 : ℝ) * (Nat.choose n 4 : ℝ) ≤ 35 * (2 : ℝ) ^ n := by exact_mod_cast hnat
  linarith

/-- Number of subsets `u ⊆ H` with `(u.erase (a, a)).card = 4` is `≤ (35 / 128) * 2 ^ H.card`. -/
theorem card_erase_loop_eq_four (H : Finset Op) (a : ℕ) :
    ((H.powerset.filter (fun u => (u.erase (a, a)).card = 4)).card : ℝ) ≤
      (35 / 128 : ℝ) * (2 : ℝ) ^ H.card := by
  by_cases hmem : (a, a) ∈ H
  · let H' := H.erase (a, a)
    have hcardH : H.card = H'.card + 1 := (Finset.card_erase_add_one hmem).symm
    let S := H.powerset.filter (fun u => (u.erase (a, a)).card = 4)
    let T := (Finset.univ : Finset Bool) ×ˢ H'.powersetCard 4
    have hbij : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun u => (decide ((a, a) ∈ u), u.erase (a, a))) ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu1, hu2⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hu2⟩⟩
        exact Finset.erase_subset_erase (a, a) (Finset.mem_powerset.mp hu1)
      · intro u1 _ u2 _ heq
        have hb : decide ((a, a) ∈ u1) = decide ((a, a) ∈ u2) := congrArg Prod.fst heq
        have her : u1.erase (a, a) = u2.erase (a, a) := congrArg Prod.snd heq
        ext x
        by_cases hx : x = (a, a)
        · subst hx; simpa using hb
        · have := congrArg (fun s => x ∈ s) her
          simpa [Finset.mem_erase, hx] using this
    have hTcard : T.card = 2 * Nat.choose H'.card 4 := by
      simp [T, Finset.card_product, Finset.card_powersetCard]
    have hcast : (S.card : ℝ) ≤ 2 * (Nat.choose H'.card 4 : ℝ) := by
      exact_mod_cast (hbij.trans_eq hTcard)
    refine hcast.trans ?_
    rw [hcardH, pow_succ']
    have hc := choose4_le H'.card
    linarith
  · have her_eq : ∀ u ∈ H.powerset, u.erase (a, a) = u := fun u hu =>
      Finset.erase_eq_of_notMem fun h => hmem (Finset.mem_powerset.mp hu h)
    have hsub : H.powerset.filter (fun u => (u.erase (a, a)).card = 4) ⊆ H.powersetCard 4 := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_powerset] at hu
      rw [her_eq u (Finset.mem_powerset.mpr hu.1)] at hu
      exact Finset.mem_powersetCard.mpr hu
    have hcast : ((H.powerset.filter (fun u => (u.erase (a, a)).card = 4)).card : ℝ) ≤
        (Nat.choose H.card 4 : ℝ) := by
      have := (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard 4 H)
      exact_mod_cast this
    exact hcast.trans (choose4_le H.card)

private theorem K4_step_ok :
    Real.sqrt (((4 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * 4)) ≤
      (21187 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 3) - 1) := by
  have hsq8 : (28284 / 10000 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 3) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : Real.sqrt (((4 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * 4)) ≤
      (21187 : ℝ) * (28284 / 10000 - 1) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]; norm_num
  linarith

private theorem K5_step_ok :
    Real.sqrt (((5 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * 5)) ≤
      (28870 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 4) - 1) := by
  have hsq16 : Real.sqrt ((2 : ℝ) ^ 4) = 4 := by
    rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq16]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Real.sq_sqrt (by positivity)]; norm_num

private theorem K6_step_ok :
    Real.sqrt (((6 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * 6)) ≤
      (40743 : ℝ) * (Real.sqrt ((2 : ℝ) ^ 5) - 1) := by
  have hsq32 : (56568 / 10000 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ 5) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : Real.sqrt (((6 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * 6)) ≤
      (40743 : ℝ) * (56568 / 10000 - 1) := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by positivity)]; norm_num
  linarith

/-- Single-subset AC bound for any `u ⊆ high s a` with `r + 1 ≤ (u.erase (a, a)).card` (`r ∈ {3, 4, 5}`). -/
private theorem with_cut_K {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (u w : Finset Op) (a l r D : ℕ) (K : ℝ)
    (hw : orderedEdges w) (he : ∀ p ∈ w, p.1 < a)
    (hu : orderedEdges u) (hd : ∀ p ∈ u, p.1 = a)
    (hv : ∀ p ∈ u, WideReady v p.1 ∧ WideReady v p.2)
    (hcard : r + 1 ≤ (u.erase (a, a)).card)
    (hK0 : 0 ≤ K)
    (hK_base : Real.sqrt ((2 : ℝ) ^ (r + 1)) ≤ K)
    (hK_step : Real.sqrt (((r + 1 : ℕ) : ℝ) * (1117 / 1600 : ℝ) * (2 : ℝ) ^ (21 + 2 * (r + 1))) ≤
      K * (Real.sqrt ((2 : ℝ) ^ r) - 1))
    (hfine_of : ∀ {α : Type} [Fintype α] (F : RingTape → α → Space), WideQuality F →
      ∀ L : RingTape → α → α → Marks, (𝔼 R, 𝔼 x, 𝔼 y, areaK (r + 1) (F R x) (F R y) (L R x y)) ≤ 1 / 2 ^ D) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ regularWide v u a l R z ∧
      edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      256 * K * Real.sqrt ((2 : ℝ) ^ (w.card + r * l) / (2 : ℝ) ^ D) := by
  obtain ⟨bs, hdec, hmem, hrem⟩ := extract_topK r u a hu hd hcard
  have hp0 : (a, bs 0) ∈ u := (hmem 0).1
  obtain ⟨α, _, _, F, hf, _, _, hq⟩ := (hv (a, bs 0) hp0).1
  have hl : lastAt u a := fun p hp => (hd p hp).le
  let P := fun R z x => regularWide v u a l R z ∧ applied u a (v.get R z) x ∈ Grouped.targets w (v.get R z)
  have hh (R : RingTape) :
      (𝔼 z, flag (v.ok R z a ∧ regularWide v u a l R z ∧
        edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      (1 / 8) * ∑ i : Cell, 𝔼 z, 𝔼 x, flag (v.ok R z a ∧ P R z (F i R x)) := by
    refine le_trans ?_ (hf R (P R) ?_)
    · simp only [P, applied, replace_eq, le_refl]
    · intro z z' x hg h
      unfold P at h ⊢
      rw [← Exposure.stable u a hu hl _ _ hg, ← Grouped.same w a hw he _ _ hg]
      refine ⟨fun e he hlt => ?_, h.2⟩
      rw [← hg _ hlt]
      exact h.1 e he hlt
  have hcell (i : Cell) :
      (𝔼 R, 𝔼 z, 𝔼 x, flag (v.ok R z a ∧ P R z (F i R x))) ≤
        K * Real.sqrt ((2 : ℝ) ^ (w.card + r * l) / (2 : ℝ) ^ D) := by
    refine le_trans ?_ (stratifiedK v a r bs l u w (F i) hd hdec hmem hrem
      (fun j => (hv (a, bs j) (hmem j).1).2) (hfine_of (F i) (hq i)) hK0 hK_base hK_step)
    refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ =>
      Finset.expect_le_expect fun x _ => monoFlag fun ⟨hok, hreg, hmem_t⟩ =>
        ⟨hok, fun j => hreg (a, bs j) (hmem j).1 (hmem j).2, hmem_t⟩
  refine (Finset.expect_le_expect fun R _ => hh R).trans ?_
  rw [← Finset.mul_expect, Finset.expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcell i) (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

/-- Full AC subset sum (`(u.erase (a, a)).card ≥ 4`) at vertex `a`: `≤ 1 / 2^k`
(`3/4` for `r = 4`, `1/8` for `r = 5`, `1/8` for `r ≥ 6`). -/
theorem chargeAC {ρ : Type} [Fintype ρ] [Nonempty ρ]
    (v : Exposure.Trace ρ) (s : Finset Op) (a i k : ℕ)
    (hs : orderedEdges s) (hv : preparedWide v s)
    (h4 : (Grouped.low s a).card + 2 * (Grouped.high s a).card + 3 * i + 2 * k ≤ 3269)
    (h5 : (Grouped.low s a).card + 2 * (Grouped.high s a).card + 4 * i + 2 * k ≤ 3350)
    (h6 : (Grouped.low s a).card + 2 * (Grouped.high s a).card + 5 * i + 2 * k ≤ 3432) :
    (𝔼 R, 𝔼 z, flag (regularWide v (Grouped.high s a) a i R z ∧
      ∃ u ⊆ Grouped.high s a, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
        edgesum u (v.get R z) ∈ Grouped.targets (Grouped.low s a) (v.get R z))) ≤
      1 / (2 : ℝ) ^ k := by
  let H := Grouped.high s a
  let w := Grouped.low s a
  let d := H.card
  have h4' : w.card + 2 * d + 3 * i + 2 * k ≤ 3269 := h4
  have h5' : w.card + 2 * d + 4 * i + 2 * k ≤ 3350 := h5
  have h6' : w.card + 2 * d + 5 * i + 2 * k ≤ 3432 := h6
  let T4 := H.powerset.filter (fun u => (u.erase (a, a)).card = 4)
  let T5 := H.powerset.filter (fun u => (u.erase (a, a)).card = 5)
  let T6 := H.powerset.filter (fun u => 6 ≤ (u.erase (a, a)).card)
  let ev (u : Finset Op) (R : RingTape) (z : ρ) : Prop :=
    v.ok R z a ∧ regularWide v u a i R z ∧ edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z)
  have hunion :
      (𝔼 R, 𝔼 z, flag (regularWide v H a i R z ∧
        ∃ u ⊆ H, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
          edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z))) ≤
      (∑ u ∈ T4, 𝔼 R, 𝔼 z, flag (ev u R z)) +
      (∑ u ∈ T5, 𝔼 R, 𝔼 z, flag (ev u R z)) +
      (∑ u ∈ T6, 𝔼 R, 𝔼 z, flag (ev u R z)) := by
    have hpt : ∀ R z,
        flag (regularWide v H a i R z ∧
          ∃ u ⊆ H, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
            edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z)) ≤
        (∑ u ∈ T4, flag (ev u R z)) + (∑ u ∈ T5, flag (ev u R z)) + (∑ u ∈ T6, flag (ev u R z)) := by
      intro R z
      by_cases h : regularWide v H a i R z ∧
          ∃ u ⊆ H, 4 ≤ (u.erase (a, a)).card ∧ v.ok R z a ∧
            edgesum u (v.get R z) ∈ Grouped.targets w (v.get R z)
      · rw [flag_true h]
        rcases h with ⟨hreg, u, huH, hcard, hok, hmem⟩
        have hev : ev u R z := ⟨hok, fun e he hlt => hreg e (huH he) hlt, hmem⟩
        have hnn4 : 0 ≤ ∑ x ∈ T4, flag (ev x R z) := Finset.sum_nonneg fun _ _ => flag_nonneg _
        have hnn5 : 0 ≤ ∑ x ∈ T5, flag (ev x R z) := Finset.sum_nonneg fun _ _ => flag_nonneg _
        have hnn6 : 0 ≤ ∑ x ∈ T6, flag (ev x R z) := Finset.sum_nonneg fun _ _ => flag_nonneg _
        rcases (by omega : (u.erase (a, a)).card = 4 ∨ (u.erase (a, a)).card = 5 ∨ 6 ≤ (u.erase (a, a)).card)
          with hc4 | hc5 | hc6
        · have hmem4 : u ∈ T4 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr huH, hc4⟩
          have h1 : (1 : ℝ) ≤ ∑ x ∈ T4, flag (ev x R z) := by
            rw [← flag_true hev]
            exact Finset.single_le_sum (f := fun x => flag (ev x R z)) (fun _ _ => flag_nonneg _) hmem4
          linarith
        · have hmem5 : u ∈ T5 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr huH, hc5⟩
          have h1 : (1 : ℝ) ≤ ∑ x ∈ T5, flag (ev x R z) := by
            rw [← flag_true hev]
            exact Finset.single_le_sum (f := fun x => flag (ev x R z)) (fun _ _ => flag_nonneg _) hmem5
          linarith
        · have hmem6 : u ∈ T6 := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr huH, hc6⟩
          have h1 : (1 : ℝ) ≤ ∑ x ∈ T6, flag (ev x R z) := by
            rw [← flag_true hev]
            exact Finset.single_le_sum (f := fun x => flag (ev x R z)) (fun _ _ => flag_nonneg _) hmem6
          linarith
      · rw [flag_false h]
        exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => flag_nonneg _)
          (Finset.sum_nonneg fun _ _ => flag_nonneg _)) (Finset.sum_nonneg fun _ _ => flag_nonneg _)
    refine (Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => hpt R z).trans_eq ?_
    simp only [Finset.expect_add_distrib, Finset.expect_sum_comm]
  have hw_ord : orderedEdges w := fun p hp => hs p (Finset.mem_filter.mp hp).1
  have hw_lt : ∀ p ∈ w, p.1 < a := fun p hp => (Finset.mem_filter.mp hp).2
  have hu_props : ∀ u ∈ H.powerset, orderedEdges u ∧ (∀ p ∈ u, p.1 = a) ∧
      (∀ p ∈ u, WideReady v p.1 ∧ WideReady v p.2) := fun u hu => by
    have hsub := Finset.mem_powerset.mp hu
    exact ⟨fun p hp => hs p (Finset.mem_filter.mp (hsub hp)).1,
      fun p hp => (Finset.mem_filter.mp (hsub hp)).2,
      fun p hp => hv p (Finset.mem_filter.mp (hsub hp)).1⟩
  -- Category `r = 4`: `≤ (3 / 4) * (1 / 2^k)`
  have hsum4 : (∑ u ∈ T4, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤ (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) := by
    have heach : ∀ u ∈ T4, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        256 * (21187 : ℝ) * Real.sqrt ((2 : ℝ) ^ (w.card + 3 * i) / (2 : ℝ) ^ 3311) := fun u hu => by
      have ⟨hp1, hp2, hp3⟩ := hu_props u (Finset.mem_filter.mp hu).1
      exact with_cut_K v u w a i 3 3311 21187 hw_ord hw_lt hp1 hp2 hp3
        (by rw [(Finset.mem_filter.mp hu).2]) (by norm_num)
        (by rw [show (2 : ℝ) ^ 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
        K4_step_ok (fun F hF => hF.fine4)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_erase_loop_eq_four H a) (by positivity)).trans ?_
    have h2d : (2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 3 * i) / (2 : ℝ) ^ 3311) =
        Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 3 * i) / (2 : ℝ) ^ 3311) := by
      rw [show (2 : ℝ) ^ d = Real.sqrt (((2 : ℝ) ^ d) ^ 2) by rw [Real.sqrt_sq (by positivity)],
          ← Real.sqrt_mul (by positivity), mul_div_assoc', ← pow_mul, ← pow_add,
          show d * 2 + (w.card + 3 * i) = w.card + 2 * d + 3 * i by ring]
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 3 * i) / (2 : ℝ) ^ 3311) ≤
        (1 / (2 : ℝ) ^ 21) * (1 / (2 : ℝ) ^ k) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul,
          mul_one_div, div_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (35 / 128 : ℝ) * (2 : ℝ) ^ d * (256 * 21187 * Real.sqrt ((2 : ℝ) ^ (w.card + 3 * i) / (2 : ℝ) ^ 3311))
        = 70 * 21187 * ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 3 * i) / (2 : ℝ) ^ 3311)) := by ring
      _ = 70 * 21187 * Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 3 * i) / (2 : ℝ) ^ 3311) := by rw [h2d]
      _ ≤ 70 * 21187 * ((1 / (2 : ℝ) ^ 21) * (1 / (2 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ ≤ (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Category `r = 5`: `≤ (1 / 8) * (1 / 2^k)`
  have hsum5 : (∑ u ∈ T5, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤ (1 / 8 : ℝ) * (1 / (2 : ℝ) ^ k) := by
    have heach : ∀ u ∈ T5, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        256 * (28870 : ℝ) * Real.sqrt ((2 : ℝ) ^ (w.card + 4 * i) / (2 : ℝ) ^ 3407) := fun u hu => by
      have ⟨hp1, hp2, hp3⟩ := hu_props u (Finset.mem_filter.mp hu).1
      exact with_cut_K v u w a i 4 3407 28870 hw_ord hw_lt hp1 hp2 hp3
        (by rw [(Finset.mem_filter.mp hu).2]) (by norm_num)
        (by apply le_of_sq_le_sq _ (by norm_num); rw [Real.sq_sqrt (by norm_num)]; norm_num)
        K5_step_ok (fun F hF => hF.fine5)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard5 : (T5.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hsub : T5 ⊆ H.powerset := Finset.filter_subset _ _
      exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_powerset H))
    refine (mul_le_mul_of_nonneg_right hcard5 (by positivity)).trans ?_
    have h2d : (2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 4 * i) / (2 : ℝ) ^ 3407) =
        Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 4 * i) / (2 : ℝ) ^ 3407) := by
      rw [show (2 : ℝ) ^ d = Real.sqrt (((2 : ℝ) ^ d) ^ 2) by rw [Real.sqrt_sq (by positivity)],
          ← Real.sqrt_mul (by positivity), mul_div_assoc', ← pow_mul, ← pow_add,
          show d * 2 + (w.card + 4 * i) = w.card + 2 * d + 4 * i by ring]
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 4 * i) / (2 : ℝ) ^ 3407) ≤
        (1 / (2 : ℝ) ^ 28) * (1 / (2 : ℝ) ^ k) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul,
          mul_one_div, div_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ d * (256 * 28870 * Real.sqrt ((2 : ℝ) ^ (w.card + 4 * i) / (2 : ℝ) ^ 3407))
        = 256 * 28870 * ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 4 * i) / (2 : ℝ) ^ 3407)) := by ring
      _ = 256 * 28870 * Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 4 * i) / (2 : ℝ) ^ 3407) := by rw [h2d]
      _ ≤ 256 * 28870 * ((1 / (2 : ℝ) ^ 28) * (1 / (2 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ ≤ (1 / 8 : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Category `r ≥ 6`: `≤ (1 / 8) * (1 / 2^k)`
  have hsum6 : (∑ u ∈ T6, 𝔼 R, 𝔼 z, flag (ev u R z)) ≤ (1 / 8 : ℝ) * (1 / (2 : ℝ) ^ k) := by
    have heach : ∀ u ∈ T6, (𝔼 R, 𝔼 z, flag (ev u R z)) ≤
        256 * (40743 : ℝ) * Real.sqrt ((2 : ℝ) ^ (w.card + 5 * i) / (2 : ℝ) ^ 3504) := fun u hu => by
      have ⟨hp1, hp2, hp3⟩ := hu_props u (Finset.mem_filter.mp hu).1
      exact with_cut_K v u w a i 5 3504 40743 hw_ord hw_lt hp1 hp2 hp3
        (Finset.mem_filter.mp hu).2 (by norm_num)
        (by rw [show (2 : ℝ) ^ 6 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
        K6_step_ok (fun F hF => hF.fine6)
    refine (Finset.sum_le_sum heach).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard6 : (T6.card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hsub : T6 ⊆ H.powerset := Finset.filter_subset _ _
      exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_powerset H))
    refine (mul_le_mul_of_nonneg_right hcard6 (by positivity)).trans ?_
    have h2d : (2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 5 * i) / (2 : ℝ) ^ 3504) =
        Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 5 * i) / (2 : ℝ) ^ 3504) := by
      rw [show (2 : ℝ) ^ d = Real.sqrt (((2 : ℝ) ^ d) ^ 2) by rw [Real.sqrt_sq (by positivity)],
          ← Real.sqrt_mul (by positivity), mul_div_assoc', ← pow_mul, ← pow_add,
          show d * 2 + (w.card + 5 * i) = w.card + 2 * d + 5 * i by ring]
    have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 5 * i) / (2 : ℝ) ^ 3504) ≤
        (1 / (2 : ℝ) ^ 36) * (1 / (2 : ℝ) ^ k) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity), mul_pow, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul,
          mul_one_div, div_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity),
          one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ d * (256 * 40743 * Real.sqrt ((2 : ℝ) ^ (w.card + 5 * i) / (2 : ℝ) ^ 3504))
        = 256 * 40743 * ((2 : ℝ) ^ d * Real.sqrt ((2 : ℝ) ^ (w.card + 5 * i) / (2 : ℝ) ^ 3504)) := by ring
      _ = 256 * 40743 * Real.sqrt ((2 : ℝ) ^ (w.card + 2 * d + 5 * i) / (2 : ℝ) ^ 3504) := by rw [h2d]
      _ ≤ 256 * 40743 * ((1 / (2 : ℝ) ^ 36) * (1 / (2 : ℝ) ^ k)) := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ ≤ (1 / 8 : ℝ) * (1 / (2 : ℝ) ^ k) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

end Circuit.FringeWide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
