import FormalProof4FHE.LWE.GSWOneCircularWalshMachineEnergy

/-! # Correlation of read-once permutation branching programs -/

open scoped BigOperators Classical ComplexConjugate
namespace FormalProof4FHE.LWE.GSWOneCircular.WalshMachine

open Prediction
open Parity (combine)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal
open Filter
open LeftoverHash (binarySubsetSum)
open Finset

/-! ## The response vector of a permutation branching program -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Perm" => Equiv.Perm S
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

/-- A permutation branching program in a fixed bit order. Its final output
is a bounded function of the last state. -/
inductive Reader (S : Type) : ℕ → Type
  | done (v : S → ℝ) (hv : ∀ x, |v x| ≤ 1) : Reader S 0
  | next {n : ℕ} (p q : Equiv.Perm S) (rest : Reader S n) : Reader S (n+1)

def evaluate : {n : ℕ} → Reader S n → Bits n → S → ℝ
  | _, .done v _, _, x => v x
  | _, .next p q r, s, x => evaluate r (Fin.tail s) (if s 0 then q x else p x)

theorem first_bit (F : Bits (n+1) → ℂ) :
    (𝔼 s, F s) = ((𝔼 s : K, F (Fin.cons false s)) + 𝔼 s : K, F (Fin.cons true s)) / 2 := by
  let e : Bool × K ≃ Bits (n+1) := Fin.consEquiv (fun _ ↦ Bool)
  rw [← Fintype.expect_equiv e (fun x ↦ F (e x)) F (fun _ ↦ rfl)]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,e,Fin.consEquiv_apply]
  ring

noncomputable def response (χ : Dual) (T : Rows) (r : Reader S n) (x : S) :=
  signal χ T (fun s ↦ evaluate r s x)

omit [Fintype S] [Fintype G] in
theorem advance (χ : Dual) (T : Fin (n+1) → G) (p q : Perm) (r : Reader S n) :
    response χ T (.next p q r) =
      step p q (χ (T 0)) (response χ (Fin.tail T) r) := by
  ext x : 1
  unfold response signal step
  rw [first_bit]
  have he (b : Bool) (s : K) :
      χ (binarySubsetSum T (Fin.cons b s)) =
        (if b then χ (T 0) else 1) * χ (binarySubsetSum (Fin.tail T) s) := by
    rw [WalshProduct.subset_product,Fin.prod_univ_succ,WalshProduct.subset_product]
    simp [Fin.tail]
  simp only [evaluate,Fin.cons_zero,Fin.tail_cons,he,Bool.false_eq_true,ite_false,ite_true,one_mul,
    mul_left_comm _ (χ (T 0)),← Finset.mul_expect]

end

/-! ## A product bound independent of the program -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

theorem energy_le (χ : Dual) (T : Rows) (r : Reader S n) (hw : Fintype.card S ≤ w)
    (hp : 0 < w) :
    energy (response χ T r) ≤ w * ∏ i, ratio w (χ (T i)) := by
  induction r with
  | done v hv =>
    have hb (x : S) : ‖response χ T (.done v hv) x‖ ≤ 1 := by
      refine (norm_mean _).trans (Finset.expect_le univ_nonempty fun s _ ↦ ?_)
      simp only [norm_mul,χ.norm_apply,mul_one,Complex.norm_real,Real.norm_eq_abs,evaluate]
      exact hv x
    unfold energy
    refine (Finset.sum_le_sum (fun x _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).mpr hw
  | next p q r ih =>
    rw [advance,Fin.prod_univ_succ]
    refine (contraction _ _ _ hw hp (χ.norm_apply _)).trans ?_
    rw [mul_left_comm (w:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih (Fin.tail T)) (ratio_nonneg hp _)

theorem one_state (χ : Dual) (T : Rows) (r : Reader S n) (hw : Fintype.card S ≤ w)
    (hp : 0 < w) (x : S) :
    ‖signal χ T (fun s ↦ evaluate r s x)‖^2 ≤ w * ∏ i, ratio w (χ (T i)) :=
  le_trans (single_le_sum (f := fun y ↦ ‖response χ T r y‖^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ x)) (energy_le χ T r hw hp)

end

/-! ## Changing the read order and flipping any set of inputs -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Perm" => Equiv.Perm S
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

def flip : {n : ℕ} → Bits n → Reader S n → Reader S n
  | _, _, .done v hv => .done v hv
  | _, u, .next p q r =>
    .next (if u 0 then q else p) (if u 0 then p else q) (flip (Fin.tail u) r)

omit [Fintype S] in
theorem flip_apply (u s : K) (r : Reader S n) (x : S) :
    evaluate (flip u r) s x = evaluate r (combine u s) x := by
  induction r generalizing x with
  | done => rfl
  | next p q r ih =>
    rw [flip,evaluate,evaluate,ih]
    have he : (combine u s) 0 = ((u 0) ^^ (s 0)) := rfl
    rw [he]
    cases u 0 <;> cases s 0 <;> rfl

/-- The state set, order, starting state, output map and transitions are
allowed to vary with the complete normalized view. -/
def Program (w : ℕ) (f : Fn) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (r : Reader I n) (x : I) (π : Equiv.Perm (Fin n)),
    Fintype.card I ≤ w ∧ ∀ s, f s = evaluate r (s ∘ π) x

theorem Program.translate {f : Fn} (h : Program w f) (u : K) :
    Program w (fun s ↦ f (combine u s)) := by
  obtain ⟨I,hI,r,x,π,hw,hf⟩ := h
  exact ⟨I,hI,flip (u ∘ π) r,x,π,hw,fun s ↦ (hf _).trans (flip_apply _ _ r x).symm⟩

omit [Fintype S] [Fintype G] in
theorem permute (χ : Dual) (T : Rows) (r : Reader S n) (x : S) (π : Equiv.Perm (Fin n)) :
    signal χ T (fun s ↦ evaluate r (s ∘ π) x) =
      signal χ (T ∘ π) (fun s ↦ evaluate r s x) := by
  apply Fintype.expect_equiv (π.symm.arrowCongr (Equiv.refl Bool))
  intro s
  have he : π.symm.arrowCongr (Equiv.refl Bool) s = s ∘ π := rfl
  simp only [he,WalshProduct.subset_product,Function.comp_apply]
  exact congrArg (_ * ·) (Fintype.prod_equiv π.symm _ _ (fun i ↦ by simp))

theorem Program.bound {f : Fn} (h : Program w f) (hp : 0 < w) (χ : Dual) (T : Rows) :
    ‖signal χ T f‖^2 ≤ w * ∏ i, ratio w (χ (T i)) := by
  obtain ⟨I,hI,r,x,π,hw,hf⟩ := h
  rw [funext hf,permute]
  exact (one_state χ _ r hw hp x).trans_eq (congrArg ((w:ℝ) * ·)
    (Equiv.prod_comp π (fun i ↦ ratio w (χ (T i)))))

end

/-! ## Random orders and random programs with varying state sets -/

section

variable {n w j t : ℕ} {S : Type} [Fintype S] {G : Type} [AddCommGroup G] [Fintype G]
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G

/-- The random choice may itself depend on the normalized view.
The orientation bits are read only after this choice. -/
def Random (w : ℕ) (f : Fn) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (g : I → (Bits n → ℝ)),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Program w (g i)) ∧
    ∀ s, f s = ∑ i, p i * g i s

theorem Program.random {f : Fn} (h : Program w f) : Random w f :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,by simp,fun _ ↦ h,by simp⟩

theorem Random.translate {f : Fn} (h : Random w f) (u : K) :
    Random w (fun s ↦ f (combine u s)) := by
  obtain ⟨I,hI,p,g,hp,ht,hg,he⟩ := h
  exact ⟨I,hI,p,fun i s ↦ g i (combine u s),hp,ht,fun i ↦ (hg i).translate u,fun s ↦ he _⟩

theorem Random.bound {f : Fn} (h : Random w f) (hw : 0 < w) (χ : Dual) (T : Rows) :
    ‖signal χ T f‖^2 ≤ w * ∏ i, ratio w (χ (T i)) := by
  obtain ⟨I,hI,p,g,hp,ht,hg,he⟩ := h
  let R := w * ∏ i, ratio w (χ (T i))
  have hr : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ ↦ ratio_nonneg hw _)
  have hb (i : I) : ‖signal χ T (g i)‖ ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le ((hg i).bound hw χ T)
  have hm : signal χ T f = ∑ i, (p i:ℂ)*signal χ T (g i) := by
    simp only [signal,he,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc,
      Finset.expect_sum_comm,← Finset.mul_expect]
  rw [hm]
  refine (Real.le_sqrt (norm_nonneg _) hr).mp ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i, p i * Real.sqrt R := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hb i) (hp i)
    _ = _ := by rw [← sum_mul,ht,one_mul]

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshMachine
