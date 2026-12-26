import FormalProof4FHE.LWE.GSWOneCircularNativeShiftFeatures

/-! # Two random restrictions for one-sided certificates and Boolean formulas -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
open Prediction BooleanRestriction

section

variable {n v u w m t L d a : ℕ}
local notation "Fn" => Bits n → Bool
local notation "small" => (1/2:ℝ)^t
local notation "Tapes" => Tape v L d
local notation "First" => Bits n × Tape n (8*w) 1
local notation "Last" => Bits v × Tape v (8*t) d
local notation "State" => Rho n L

/-- One of the two answers can always be certified by fixing at most w bits.
The set of positions can depend on the input. -/
def Witness (w : ℕ) (f : Fn) :=
  ∃ b : Bool, ∀ s, f s = b → ∃ S : Finset (Fin n), S.card ≤ w ∧
    ∀ r, (∀ i ∈ S, r i = s i) → f r = b

theorem of_short {f : Fn} (hf : Short (w+1) f) : Witness w f := by
  refine ⟨true,fun x hx ↦ ?_⟩
  obtain ⟨S,hs,he⟩ := certificate hf x
  exact ⟨S,by omega,fun y hy ↦ (he y hy).trans hx⟩

theorem of_set {f : Fn} (S : Finset (Fin n)) (hs : S.card ≤ w)
    (he : ∀ r s, (∀ i ∈ S, r i = s i) → f r = f s) : Witness w f :=
  ⟨true,fun s h ↦ ⟨S,hs,fun r heq ↦ (he r s heq).trans h⟩⟩

theorem Witness.xor {f : Fn} (h : Witness w f) (a : Bits n) :
    Witness w (f ∘ Parity.combine a) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun s hs ↦ ?_⟩
  obtain ⟨S,hu,he⟩ := hb _ hs
  refine ⟨S,hu,fun r hr ↦ he _ (fun i hi ↦ ?_)⟩
  exact congrArg (fun x ↦ a i ^^ x) (hr i hi)

theorem map_short {f : Fn} (hf : Short t f) (b : Bool → Bool) :
    Short t (fun x ↦ b (f x)) := by
  induction hf with
  | leaf => exact .leaf _ _
  | branch i _ _ ih jh =>
    convert Short.branch i ih jh using 1
    funext x
    cases h : x i <;> simp [h]

theorem one_draw (hl : 0 < L) (hw : 8*w ≤ L) {f : Fn} (h : Witness w f) :
    (𝔼 ρ : State, miss t (f ∘ run ρ)) ≤ small := by
  obtain ⟨b,hb⟩ := h
  let g := fun s ↦ decide (f s = b)
  have hc : ∀ x, g x = true → ∃ S : Finset (Fin n), S.card ≤ w ∧
      ∀ y, (∀ i ∈ S, y i = x i) → g y = true := by
    simpa only [g,decide_eq_true_iff] using hb
  obtain ⟨T,ht,he⟩ := represent hc
  refine le_trans (Finset.expect_le_expect fun ρ _ ↦ ?_) (switch_mean hl hw t T ht)
  rw [← he]
  by_cases hh : Short t (g ∘ run ρ)
  · have hs : Short t (f ∘ run ρ) := by
      convert map_short hh (fun z ↦ decide (z = b)) using 1
      funext x
      simp only [Function.comp_apply,g]
      apply Bool.eq_iff_iff.mpr
      cases b <;> simp
    simp [bad,hh,miss,hs]
  · simpa only [bad,hh,not_false_eq_true,ite_true] using (miss_bounds t (f ∘ run ρ)).2

theorem first_stage (hn : v ≤ n) (hr : v * ((2*(8*w)+1) * t) ≤ n)
    (hw : 0 < w) {f : Fn} (h : Witness w f) :
    (𝔼 p : First, miss t (f ∘ sample hn p)) ≤ ((v:ℝ)+1) * small := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  refine le_trans (Finset.expect_le_expect (fun ρ _ ↦ sample_miss hn f x ρ)) ?_
  rw [Finset.expect_add_distrib,mean_cons,add_comm (v:ℝ) 1,add_mul,one_mul]
  apply add_le_add _ (enough_frequent (by simpa using hr))
  apply Finset.expect_le Finset.univ_nonempty
  intro τ _
  exact one_draw (L := 8*w) (by positivity) le_rfl (h.xor x)

variable {P : Type} [Fintype P] [Nonempty P]

theorem extend_layers (hl : 0 < L) (hw : 8*t ≤ L) (ht : 0 < t)
    (e : P → Bits v → Bits a) {δ : ℝ} (hd : small ≤ δ)
    (he : ∀ j, (𝔼 p, miss t (fun x ↦ e p x j)) ≤ δ)
    {f : Bits a → Bool} (hf : Formula m d f) :
    (𝔼 p, 𝔼 ρ : Tapes, miss t (f ∘ e p ∘ cascade ρ)) ≤ ((m:ℝ)+1)^d * δ := by
  have hδ : 0 ≤ δ := le_trans (by positivity) hd
  induction hf with
  | @input d f ha =>
    refine le_trans (b := δ) ?_ (le_mul_of_one_le_left hδ (one_le_pow₀ (by simp)))
    cases ha with
    | const b =>
      have hc : Short t (fun _ : Bits v ↦ b) :=
        (Short.leaf 0 _).mono ht
      simpa [miss,Function.comp_def,hc] using hδ
    | bit i b =>
      refine le_trans (Finset.expect_le_expect fun p _ ↦ ?_) (he i)
      apply Finset.expect_le Finset.univ_nonempty
      intro ρ _
      by_cases h : Short t (fun x ↦ e p x i)
      · have hz := (map_short h b).pull (cascade_wiring ρ)
        rw [show miss t (fun x ↦ e p x i) = 0 by simp [miss,h]]
        exact le_of_eq (ite_eq_left hz)
      · rw [show miss t (fun x ↦ e p x i) = 1 by simp [miss,h]]
        exact (miss_bounds _ _).2
  | neg _ ih =>
    exact (Finset.expect_le_expect fun p _ ↦
      Finset.expect_le_expect fun ρ _ ↦ miss_neg _ _).trans ih
  | @any d r hr f _ ih =>
    refine (Finset.expect_le_expect fun p _ ↦
      gate_average (d := d) (fun j ↦ f j ∘ e p) hl hw).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Finset.expect_sum_comm]
    refine le_trans (add_le_add (le_refl _) (Finset.sum_le_sum fun i _ ↦ ih i)) ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    have hb : (1:ℝ) ≤ (m+1:ℝ)^d := one_le_pow₀ (by simp)
    calc
      _ ≤ (m+1:ℝ)^d * δ + m * ((m+1:ℝ)^d * δ) :=
        add_le_add (hd.trans (le_mul_of_one_le_left hδ hb))
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity))
      _ = _ := by ring

local notation "Coins" => (First) × (Last)

noncomputable def drawBoth (hn : v ≤ n) (hv : u ≤ v) (p : Coins) :=
  sample hn p.1 ∘ sample hv p.2

theorem uniformBoth (hn : v ≤ n) (hv : u ≤ v) :
    NativeSlice.Uniform (drawBoth (w := w) (t := t) (d := d) hn hv) := by
  intro F
  rw [← Finset.univ_product_univ,Finset.expect_product]
  rw [sample_uniform (L := 8*w) (d := 1) hn F]
  apply Finset.expect_congr rfl
  intro p _
  exact sample_uniform (L := 8*t) (d := d) hv (F ∘ sample hn p)

theorem injectiveBoth (hn : v ≤ n) (hv : u ≤ v) (p : Coins) :
    Function.Injective (drawBoth hn hv p) :=
  (NativeCode.sample_inj hn p.1).comp (NativeCode.sample_inj hv p.2)

noncomputable def costBound (m d v u t : ℕ) :=
  ((m:ℝ)+1)^d * (((v:ℝ)+1)*(1/2:ℝ)^t) + u*(1/2:ℝ)^t

theorem two_stages (hn : v ≤ n) (hv : u ≤ v)
    (hr : v * ((2*(8*w)+1)*t) ≤ n) (hu : u * ((2*(8*t)+1)^d*t) ≤ v)
    (hw : 0 < w) (ht : 0 < t)
    (e : Bits n → Bits a) (he : ∀ j, Witness w (fun x ↦ e x j))
    {f : Bits a → Bool} (hf : Formula m d f) :
    (𝔼 p : Coins, miss t ((f ∘ e) ∘ drawBoth hn hv p)) ≤ costBound m d v u t := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  conv_lhs => arg 2; ext p; rw [← Finset.univ_product_univ,Finset.expect_product]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  refine le_trans (Finset.expect_le_expect fun p _ ↦
    Finset.expect_le_expect fun ρ _ ↦ sample_miss hv ((f ∘ e) ∘ sample hn p) x ρ) ?_
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  apply add_le_add _ (enough_frequent hu)
  let E := fun p : First ↦ e ∘ sample hn p ∘ Parity.combine x
  have hh (j) : (𝔼 p : First, miss t (fun z ↦ E p z j)) ≤ ((v:ℝ)+1)*small := by
    refine le_trans (Finset.expect_le_expect fun p _ ↦ ?_) (first_stage hn hr hw (he j))
    by_cases hj : Short t ((fun y ↦ e y j) ∘ sample hn p)
    · have hz : Short t (fun z ↦ E p z j) := hj.pull (xor_wiring x)
      simp [miss,hz,hj]
    · rw [show miss t ((fun y ↦ e y j) ∘ sample hn p) = 1 by simp [miss,hj]]
      exact (miss_bounds _ _).2
  exact extend_layers (L := 8*t) (by positivity) le_rfl ht E
    (le_mul_of_one_le_left (by positivity) (by simp)) hh hf

end

/-! ## An estimate for any distribution of injective restrictions -/

section

variable {n v u w m t L d a : ℕ}

open NativeCode
open NativeSlice (Uniform)
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "glen" => NativeAux.bits k
variable {P : Type} [Fintype P] [Nonempty P]

def Simple (t : ℕ) (σ : P → Bits u → Bits n) (δ : ℝ) (A : Bits n → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (q : I → ℝ) (f : I → Bits n → Bool),
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
    (∀ i, (𝔼 p, miss t (f i ∘ σ p)) ≤ δ) ∧
    (∀ s, A s = ∑ i, q i * bitValue (f i s))

theorem pieces {A : Scores} {σ : P → Bits u → Ks}
    (hi : ∀ p, Function.Injective (σ p)) (hu : Uniform σ)
    (hr : (2*u+1)^t * 2^(glen + 2*k) ≤ 2^u)
    {δ : ℝ} (h : ∀ X, Simple t σ δ (A X)) :
    Pieces k A δ := by
  refine ⟨0,u,Unit,P,inferInstance,inferInstance,inferInstance,fun _ ↦ σ,fun _ ↦ A,
    fun _ _ ↦ δ,by simp,fun _ ↦ hi,fun _ ↦ hu,fun _ ↦ ?_,by simp,by simp⟩
  choose I hI q f hq hs hf he using h
  choose G hg hb hc hd using fun X ↦
    expand_mixture σ (q X) (f X) (hq X) (hs X) (hf X) (he X)
  let W := fun a p X ↦ G X a p
  have hw (a : ℝ) (ha : |a| ≤ 1) (p) : Low k 0 (W a p) :=
    ⟨fun X ↦ hb X a ha p,(Nat.mul_le_mul_right _ (expanded_rank (W a p)
      (fun X ↦ hg X a p))).trans hr⟩
  refine ⟨W 0,W 1,hw _ (by norm_num),hw _ (by norm_num),fun p X x ↦ hc X p x,?_⟩
  intro X
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun x _ ↦ hd X x)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open OracleComp

variable {J : Type} [Fintype J] [Nonempty J] {r : ℕ}

def together (ρ : J → Bits n → Bits r) (σ : P → Bits u → Bits n) (p : J × P) :=
  ρ p.1 ∘ σ p.2

omit [Nonempty P] [Nonempty J] in
theorem uniform_together {ρ : J → Bits n → Bits r} {σ : P → Bits u → Bits n}
    (hρ : Uniform ρ) (hσ : Uniform σ) : Uniform (together ρ σ) := by
  intro F
  rw [← Finset.univ_product_univ,Finset.expect_product,hρ]
  apply Finset.expect_congr rfl
  intro j _
  exact hσ (F ∘ ρ j)

theorem simple_of_observer {X : Type} {S : Signals X} {D : X → ProbComp Bool}
    (h : BooleanRestriction.Observer S m d D)
    (hn : v ≤ n) (hv : u ≤ v) (hr : v * ((2*(8*w)+1)*t) ≤ n)
    (hu : u * ((2*(8*t)+1)^d*t) ≤ v) (hw : 0 < w) (ht : 0 < t)
    (ρ : J → Bits n → Bits r) (Y : Bits r → X)
    (hy : ∀ g ∈ S, ∀ j, Witness w (g ∘ Y ∘ ρ j)) :
    Simple t (together ρ (drawBoth (w := w) (t := t) (d := d) hn hv))
      (costBound m d v u t) (fun s ↦ Sketch.accept (D (Y s))) := by
  obtain ⟨I,hI,q,a,e,f,hq,hs,he,hf,ha⟩ := h
  refine ⟨I,hI,q,fun i ↦ f i ∘ e ∘ Y,hq,hs,?_,fun s ↦ ha (Y s)⟩
  intro i
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro j _
  exact two_stages hn hv hr hu hw ht (e ∘ Y ∘ ρ j)
    (fun l ↦ hy _ (he l) j) (hf i)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeWitness
