import FormalProof4FHE.LWE.GSWOneCircularIntervalAC0Security

/-! # Parity correlation for growing-depth circuits with shared gates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedLayers
open Prediction
open BooleanRestriction (Short Literal run run_wiring Rho Tape cascade miss miss_bounds)
open NativeParity (Corr)

/-! ## Unbounded fan-in circuits with shared gates and free negation -/

section

variable {X : Type} {n d m a t L : ℕ}
local notation "wire" => X → Bool
local notation "bank" => Set (X → Bool)
local notation "BitsX" => Bits n → X
local notation "small" => (1/2:ℝ)^t

/-- Constants, reuse and arbitrary unary maps carry no layer cost. -/
def close (S : bank) : bank :=
  {f | (∃ b, f = fun _ ↦ b) ∨ ∃ g ∈ S, ∃ h : Bool → Bool, f = h ∘ g}

def gate (S : bank) (f : wire) :=
  ∃ (u : ℕ) (g : Fin u → X → Bool), (∀ j, g j ∈ S) ∧
    ∀ x, f x = decide (∃ j, g j x = true)

/-- Each layer can reuse any input or earlier gate. The only charged
operations are the new unbounded fan-in disjunctions. Negation permits
conjunction by De Morgan's law. -/
inductive Layers (W : bank) (m : ℕ) : ℕ → bank → Prop
  | start : Layers W m 0 (close W)
  | add {S : bank} {d a : ℕ} (prev : Layers W m d S)
      (g : Fin a → X → Bool) (ha : a ≤ m) (hg : ∀ i, gate S (g i)) :
      Layers W m (d+1) (close (S ∪ Set.range g))

def Circuit (W : bank) (m d : ℕ) (f : wire) :=
  ∃ S, Layers W m d S ∧ f ∈ S

def Simple (t : ℕ) (S : bank) (θ : BitsX) := ∀ f ∈ S, Short t (f ∘ θ)

theorem unary (h : Bool → Bool) {f : Bits n → Bool} (hf : Short t f) :
    Short t (h ∘ f) := by
  induction hf with
  | leaf => exact .leaf _ _
  | branch i _ _ hl hr =>
    convert Short.branch i hl hr using 1
    funext x
    cases hx : x i <;> simp [hx]

theorem closed {S : bank} {θ : BitsX} (ht : 2 ≤ t) (hs : Simple t S θ) :
    Simple t (close S) θ := by
  rintro _ (⟨b,rfl⟩|⟨g,hg,h,rfl⟩)
  · exact ((Literal.const b).short).mono ht
  exact unary h (hs g hg)

theorem compose {S : bank} {θ : BitsX} (hs : Simple t S θ) (ρ : Rho n L) :
    Simple t S (θ ∘ run ρ) :=
  fun f hf ↦ (hs f hf).pull (run_wiring _)

theorem one {S : bank} {θ : BitsX} (hs : Simple t S θ) (hl : 0 < L) (hw : 8*t ≤ L)
    {f : wire} (hf : gate S f) :
    (𝔼 ρ : Rho n L, miss t (f ∘ (θ ∘ run ρ))) ≤ small := by
  obtain ⟨u,g,hg,he⟩ := hf
  have h := BooleanRestriction.gate_step (fun i ↦ g i ∘ θ) hl hw
  have h₀ (i) : miss t (g i ∘ θ) = 0 := by simp [miss,hs _ (hg i)]
  simp only [h₀,Finset.sum_const_zero,add_zero] at h
  rw [funext he]
  exact h

end

/-! ## A single bad event for the whole set of available signals -/

section

variable {X : Type} {n d m a t L : ℕ}
local notation "bank" => Set (X → Bool)
local notation "BitsX" => Bits n → X
local notation "small" => (1/2:ℝ)^t

noncomputable def failure (t : ℕ) (S : bank) (θ : BitsX) : ℝ :=
  if Simple t S θ then 0 else 1

theorem passes {S : bank} {θ : BitsX} (ht : 2 ≤ t) (hs : Simple t S θ)
    (g : Fin a → X → Bool) (ρ : Rho n L) :
    failure t (close (S ∪ Set.range g)) (θ ∘ run ρ) ≤
      ∑ i, miss t (g i ∘ (θ ∘ run ρ)) := by
  by_cases h : ∀ i, Short t (g i ∘ (θ ∘ run ρ))
  · have hu : Simple t (close (S ∪ Set.range g)) (θ ∘ run ρ) := by
      apply closed ht
      rintro f (hf|⟨i,rfl⟩)
      · exact compose hs ρ f hf
      exact h _
    rw [failure,ite_eq_left hu]
    exact Finset.sum_nonneg fun _ _ ↦ (miss_bounds _ _).1
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ miss t (g j ∘ (θ ∘ run ρ)))
    (fun _ _ ↦ (miss_bounds _ _).1) (Finset.mem_univ i))
  rw [miss,ite_eq_right hi]
  unfold failure
  split <;> norm_num

theorem next {S : bank} {θ : BitsX} (ht : 2 ≤ t) (hl : 0 < L) (hw : 8*t ≤ L)
    (g : Fin a → X → Bool) (ha : a ≤ m) (hg : ∀ i, gate S (g i)) :
    (𝔼 ρ : Rho n L, failure t (close (S ∪ Set.range g)) (θ ∘ run ρ)) ≤
      failure t S θ + m * small := by
  by_cases hs : Simple t S θ
  · rw [show failure t S θ = 0 by simp [failure,hs],zero_add]
    refine (Finset.expect_le_expect fun ρ _ ↦ passes ht hs g ρ).trans ?_
    rw [Finset.expect_sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ one hs hl hw (hg i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)
  rw [show failure t S θ = 1 by simp [failure,hs]]
  refine le_add_of_le_of_nonneg (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ ?_)
    (by positivity)
  unfold failure
  split <;> norm_num

end

/-! ## Switching every layer without expanding the circuit into a formula -/

section

variable {X : Type} {n d m a t L : ℕ}
local notation "wire" => X → Bool
local notation "small" => (1/2:ℝ)^t

variable {W S : Set (X → Bool)} {θ : Bits n → X}
open BooleanRestriction (mean_cons cascade_cons)

theorem layers (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hs : Simple t W θ)
    (hc : Layers W m d S) :
    (𝔼 ρ : Tape n L d, failure t S (θ ∘ cascade ρ)) ≤ d * (m * small) := by
  induction hc with
  | start =>
    have he (ρ : Tape n L 0) : failure t (close W) (θ ∘ cascade ρ) = 0 := by
      change failure t (close W) θ = 0
      exact ite_eq_left (closed ht hs)
    simp only [he,Finset.expect_const Finset.univ_nonempty,Nat.cast_zero,zero_mul,le_refl]
  | @add S d a prev g ha hg ih =>
    rw [mean_cons]
    simp only [cascade_cons,← Function.comp_assoc]
    refine (Finset.expect_le_expect fun τ _ ↦
      next (θ := θ ∘ cascade τ) ht hl hw g ha hg).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem circuit (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hs : Simple t W θ)
    {f : wire} (hc : Circuit W m d f) :
    (𝔼 ρ : Tape n L d, miss t ((f ∘ θ) ∘ cascade ρ)) ≤ d * (m * small) := by
  obtain ⟨S,hc,hf⟩ := hc
  refine le_trans (Finset.expect_le_expect fun ρ _ ↦ ?_) (layers hl hw ht hs hc)
  unfold failure
  split
  next h => exact (ite_eq_left (h f hf)).le
  exact (miss_bounds _ _).2

end

/-! ## Uniform sampling and parity correlation for a shared circuit -/

section

variable {X : Type} {n d m a t L : ℕ}
local notation "wire" => X → Bool
local notation "small" => (1/2:ℝ)^t

variable {W : Set (X → Bool)} {θ : Bits n → X}
open BooleanRestriction (sample sample_miss xor_wiring enough_frequent bitValue)
open NativeParity (miss_bound)

theorem sample_short {u : ℕ} (hn : u ≤ n) (hr : u * ((2*L+1)^d * t) ≤ n)
    (hl : 0 < L) (hw : 8*t ≤ L) (ht : 2 ≤ t) (hs : Simple t W θ)
    {f : wire} (hc : Circuit W m d f) :
    (𝔼 p : Bits n × Tape n L d, miss t ((f ∘ θ) ∘ sample hn p)) ≤
      d * (m * small) + u * small := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  refine le_trans (Finset.expect_le_expect (fun ρ _ ↦ sample_miss hn (f ∘ θ) s ρ)) ?_
  rw [Finset.expect_add_distrib]
  have hh : Simple t W (θ ∘ Parity.combine s) := fun g hg ↦ (hs g hg).pull (xor_wiring s)
  exact add_le_add (circuit hl hw ht hh hc) (enough_frequent hr)

noncomputable def cost (m d t : ℕ) :=
  (d:ℝ) * (m * (1/2:ℝ)^t) + t * (1/2:ℝ)^t

def Fits (n d t : ℕ) := t * ((2*(8*t)+1)^d * t) ≤ n

theorem corr {f : wire} (hf : Circuit W m d f) (hs : Simple t W θ)
    (ht : 2 ≤ t) (hr : Fits n d t) : Corr (cost m d t) (bitValue ∘ f ∘ θ) := by
  have hn : t ≤ n := by
    have : 0 < t := by omega
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (show _ ≤ n from hr)
  intro σ hσ
  rw [BooleanRestriction.sample_uniform (d := d) (L := 8*t) hn]
  exact (Finset.abs_expect_le _ _).trans
    ((Finset.expect_le_expect (fun p _ ↦ miss_bound (hσ.sample hn p)
      ((f ∘ θ) ∘ sample hn p))).trans
        (sample_short hn hr (by omega) le_rfl ht hs hf))

end

/-! ## Averaging over arbitrary private coins and local input tests -/

section

variable {X : Type} {n d m a t L : ℕ}
local notation "bank" => Set (X → Bool)

open BooleanRestriction (read_set plug bitValue)
open OracleComp
variable {W : Set (X → Bool)} {θ : Bits n → X}

/-- Only an upper bound on the number of variables on which each
signal depends is needed. Different signals may use different sets. -/
theorem local_input (h : ∀ f ∈ W, ∃ S : Finset (Fin n), S.card < t ∧
    ∀ x y, (∀ i ∈ S, x i = y i) → f (θ x) = f (θ y)) :
    Simple t W θ := by
  intro f hf
  obtain ⟨S,hs,he⟩ := h _ hf
  apply read_set S
  intro b
  have hh : (f ∘ θ) ∘ plug S b = fun _ ↦ f (θ b) := by
    funext x
    exact he _ b (fun i hi ↦ by simp [plug,hi])
  rw [hh]
  exact (Short.leaf 0 _).mono (by omega)

def Reader (W : bank) (m d : ℕ) (D : X → ProbComp Bool) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → X → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Circuit W m d (f i)) ∧
    ∀ x, Sketch.accept (D x) = ∑ i, p i * bitValue (f i x)

theorem average {D : X → ProbComp Bool} (hd : Reader W m d D)
    (hs : Simple t W θ) (ht : 2 ≤ t) (hr : Fits n d t) :
    Corr (cost m d t) (fun x ↦ Sketch.accept (D (θ x))) := by
  obtain ⟨I,hI,p,f,hp,hq,hf,he⟩ := hd
  simp_rw [he]
  exact Corr.mix p (fun i ↦ bitValue ∘ f i ∘ θ) hp hq (fun i ↦ corr (hf i) hs ht hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedLayers
