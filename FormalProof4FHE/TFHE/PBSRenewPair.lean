module
public import FormalProof4FHE.TFHE.PBSRenewShared
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096
variable (t : Twiddles) (g : Gate) (a b : Bool) (s : Setup stock)
  (rows : RowLaws stock) (y : Gate.Mask stock)

theorem marginal {P : Rear → Draw → Prop} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ r, (experiment rows).real {v | P r v} ≤ q) :
    (law rows).real {u | P u.1 u.2.1} ≤ q := by
  apply average _ _ hq
  intro r
  have hf : HasLaw Prod.fst (experiment rows) ((experiment rows).prod
      ((uniform Prefix).prod ((operand rows).prod (operand rows)))) := measurePreserving_fst.hasLaw
  rw [hf.measureReal_eq (p := P r) ((Set.to_countable _).measurableSet)]
  exact h r

def outside (w : Word) (d : Bool) := ¬ Within w.val (encodeWord d) (1/42)
def fixed (i : Fin 197) (u : Joint) :=
  outside (output t g a b (setupRear s u.1) zero (offset i) false u.2.1) (g.truth a b)

/-- The mask and displacement may be arbitrary functions of the first draw.
The permutation removes mask dependence. The finite union pays for the
remaining dependence of the chosen initial rotation on the key. -/
theorem adaptive (hk : FitsKey joint s) (hg : g.form.right = g.form.left)
    (Y : Draw → Gate.Mask stock) (E : Draw → ℤ) :
    (law rows).real {u | |E u.2.1| ≤ 204522252 ∧
      outside (output t g a b (setupRear s u.1) (Y u.2.1) (E u.2.1) false
        (inject u.2.1 u.2.2.1 u.2.2.2)) (g.truth a b)} ≤ 197*(15/2^54) := by
  let event (i : Fin 197) := {u | fixed t g a b s i (shuffle Y u)}
  have h (i) : (law rows).real (event i) ≤ 15/2^54 := by
    unfold event
    rw [(invariant rows Y).measureReal_eq (p := fixed t g a b s i)
      ((Set.to_countable _).measurableSet)]
    exact marginal rows (P := fun r v => outside (output t g a b (setupRear s r)
      zero (offset i) false v) (g.truth a b)) (by norm_num) fun r =>
        anchor t g a b (setupRear s r) rows zero ⟨hk.low,hk.high⟩ i
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le event).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)))
  rintro u ⟨he,hbad⟩
  unfold output acc at hbad
  rw [translate Y g s hg u] at hbad
  obtain ⟨i,hi⟩ := acc_grid t (drawSetup g (setupRear s (shuffle Y u).1) zero
    (shuffle Y u).2.1.1) (values (tape g false (inject u.2.1 u.2.2.1 u.2.2.2).2))
    (g.center a b) _ he
  rw [hi] at hbad
  exact Set.mem_iUnion.mpr ⟨i,hbad⟩

variable (f : Gate) (c : Bool)
def feedbackMask (v : Draw) := feedback (acc t f a b s y 0 true v)
def displacement (v : Draw) := g.form.right * residual (output t f a b s y 0 true v) (f.truth a b)

theorem small (v : Draw) (h : ¬ miss t f a b s y 0 true v) :
    |displacement t g a b s y f v| ≤ 195225786 := by
  unfold displacement
  unfold miss at h
  generalize output t f a b s y 0 true v = w at h ⊢
  have hw := (within_iff w (f.truth a b) (show 8 < 44 by decide)).mp (by simpa using not_not.mp h)
  norm_num [distance] at hw
  have hr : |residual w (f.truth a b)| ≤ 97612893 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hw
  rw [abs_mul]
  exact mul_le_mul (show |g.form.right| ≤ 2 by cases g <;> decide) hr (abs_nonneg _) (by decide)

def badPair (u : Joint) :=
  miss t f a b s y 0 true u.2.1 ∨
    outside (output t g c (f.truth a b) (setupRear s u.1)
      (feedbackMask t a b s y f u.2.1) (displacement t g a b s y f u.2.1) false
      (inject u.2.1 u.2.2.1 u.2.2.2)) (g.truth c (f.truth a b))

theorem pair (hk : FitsKey joint s) (hg : g.form.right = g.form.left) :
    (law rows).real (Set.ofPred (badPair t g a b s y f c)) ≤ 15/2^44 := by
  have h₁ := marginal rows (P := fun _ => miss t f a b s y 0 true) (by norm_num : (0:ℝ) ≤ 7/2^44)
    (fun _ => step t f a b s rows y 0 true hk (by norm_num))
  have h₂ := adaptive t g c (f.truth a b) s rows hk hg (feedbackMask t a b s y f)
    (displacement t g a b s y f)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (by norm_num)))
  intro u bad
  exact or_iff_not_imp_left.mpr fun hn => ⟨(small t g a b s y f _ hn).trans (by decide),
    Or.resolve_left bad hn⟩
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Shared
