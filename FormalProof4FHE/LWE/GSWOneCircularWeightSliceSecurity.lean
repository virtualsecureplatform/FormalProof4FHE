import FormalProof4FHE.LWE.GSWOneCircularComplementTableCircuit
import FormalProof4FHE.LWE.GSWOneCircularQueryOrbitBalanced

/-! # Stored security from the phase means at three central Hamming weights -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightSlice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open FreeSet (aux rounds)
open BoundedMoment
open ActiveSet (Full)
open IntervalCover (noise)
open Parity (combine)

open Finset
open ComplementTable (key)

/-! ## Uniform assignments within one Hamming layer -/

section

variable {α : Type} [Fintype α] [LinearOrder α]

def weight (t : α → Bool) := ∑ i, (t i).toNat

def layer (m : ℕ) : Finset (α → Bool) := univ.filter fun t ↦ weight t = m

theorem mem_layer {m : ℕ} {t : α → Bool} : t ∈ layer m ↔ weight t = m := by simp [layer]

omit [LinearOrder α] in
theorem weight_eq (t : α → Bool) : weight t = QueryOrbit.count t true := by
  have he (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  simp only [weight,he,sum_boole,Nat.cast_id]
  rfl

theorem same {s t : α → Bool} (he : weight s = weight t) :
    ∃ e : Equiv.Perm α, s = t ∘ e := by
  rw [weight_eq,weight_eq] at he
  have hc : QueryOrbit.count s = QueryOrbit.count t := by
    have ht := (QueryOrbit.count_sum s).trans (QueryOrbit.count_sum t).symm
    rw [Fintype.sum_bool,Fintype.sum_bool,he] at ht
    funext b
    cases b
    · exact Nat.add_left_cancel ht
    exact he
  obtain ⟨e,h⟩ := QueryOrbit.permute s t hc
  exact ⟨e,funext fun i ↦ ((h i (e i)).mpr rfl).1⟩

omit [LinearOrder α] in
theorem invariant (e : Equiv.Perm α) (s : α → Bool) : weight (s ∘ e) = weight s :=
  Equiv.sum_comp e (fun i ↦ (s i).toNat)

noncomputable def scramble (G : (α → Bool) → ℝ) (s : α → Bool) :=
  𝔼 e : Equiv.Perm α, G (s ∘ e)

theorem equal {s t : α → Bool} (he : weight s = weight t) (G : (α → Bool) → ℝ) :
    scramble G s = scramble G t := by
  obtain ⟨e,rfl⟩ := same he
  exact Fintype.expect_equiv ((Equiv.refl α).equivCongr e) _ _ (fun _ ↦ rfl)

theorem uniform (s : α → Bool) (G : (α → Bool) → ℝ) :
    scramble G s = 𝔼 t ∈ layer (weight s), G t := by
  have hn : (layer (α := α) (weight s)).Nonempty := ⟨s,mem_layer.mpr rfl⟩
  calc
    _ = 𝔼 t ∈ layer (weight s), scramble G t := by
      exact (expect_const hn (scramble G s)).symm.trans
        (expect_congr rfl fun _ ht ↦ equal (mem_layer.mp ht).symm G)
    _ = _ := by
      unfold scramble
      rw [expect_comm]
      refine (expect_congr rfl fun e _ ↦ ?_).trans (expect_const univ_nonempty _)
      apply Finset.expect_equiv (e.symm.arrowCongr (Equiv.refl Bool))
      · intro t
        change t ∈ layer (weight s) ↔ t ∘ e ∈ layer (weight s)
        rw [mem_layer,mem_layer,invariant]
      exact fun _ _ ↦ rfl

theorem assignment {β : Type} [Fintype β] [DecidableEq β] (e₀ : β ≃ α) (s : β → Bool) (G : (α → Bool) → ℝ) :
    (𝔼 e : β ≃ α, G (s ∘ e.symm)) =
      𝔼 t ∈ layer (weight (s ∘ e₀.symm)), G t := by
  rw [← uniform]
  exact Fintype.expect_equiv
    ((Equiv.equivCongr e₀ (Equiv.refl α)).trans (Equiv.symmEquiv α α)) _ _ (fun _ ↦ by
      simp [Function.comp_def])

end

/-! ## Counting the weight of the two copies and averaging two bits -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "Big" => Bits (aux k + aux k)
local notation "Mix" => (Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)

def pattern (i j : I) : Ks := fun l ↦ decide (l ≠ i ∧ l ≠ j)

def height (a b : Bool) := d - 2 + 2*a.toNat + 2*b.toNat

theorem total (i j : I) (h : i < j) (s : Ks) :
    weight (Sum.elim s (combine s (pattern k i j))) = height k (s i) (s j) := by
  have hd : 2 ≤ d := by omega
  have he (l : I) :
      ((s l).toNat + (combine s (pattern k i j) l).toNat) +
          (if l = i then 1 else 0) + (if l = j then 1 else 0) =
        1 + (if l = i then 2*(s i).toNat else 0) + (if l = j then 2*(s j).toNat else 0) := by
    by_cases hi : l = i
    · subst l
      cases hs : s i <;> simp [pattern,Parity.combine,h.ne,hs]
    by_cases hj : l = j
    · subst l
      cases hs : s j <;> simp [pattern,Parity.combine,hi,hs]
    cases hs : s l <;> simp [pattern,Parity.combine,hi,hj,hs]
  have ht := sum_congr (s₁ := univ) rfl (fun l _ ↦ he l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at ht
  simp only [weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,height]
  omega

theorem uniform_key (i j : I) (h : i < j) (s : Ks) (G : Big → ℝ) :
    (𝔼 e : Mix, G (key k (pattern k i j) e s)) =
      𝔼 t ∈ layer (height k (s i) (s j)), G t := by
  let e₀ : Mix := finSumFinEquiv
  let a : (Fin d ⊕ Fin d) → Bool := Sum.elim s (combine s (pattern k i j))
  have he : weight (a ∘ e₀.symm) = height k (s i) (s j) :=
    (Equiv.sum_comp e₀.symm (fun u ↦ (a u).toNat)).trans (total k i j h s)
  rw [← he]
  exact assignment e₀ a G

def flips (i j : I) (a : Bool × Bool) : Ks :=
  fun l ↦ if l = i then a.1 else if l = j then a.2 else false

theorem two (i j : I) (h : i < j) (G : Bool → Bool → ℝ) :
    (𝔼 s : Ks, G (s i) (s j)) =
      (G false false + G false true + G true false + G true true)/4 := by
  let A (a : Bool × Bool) (s : Ks) :=
    G (combine s (flips k i j a) i) (combine s (flips k i j a) j)
  have he (a : Bool × Bool) : (𝔼 s : Ks, G (s i) (s j)) = 𝔼 s, A a s := by
    symm
    refine Fintype.expect_equiv (Parity.flipBy (flips k i j a)) _ _ fun s ↦ ?_
    simp [A,Parity.flipBy,Parity.combine,Bool.xor_comm]
  have he' (s : Ks) : (𝔼 a : Bool × Bool, A a s) =
      (G false false + G false true + G true false + G true true)/4 := by
    rw [NativePad.avg_prod]
    simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
    cases hi : s i <;> cases hj : s j <;>
      simp [A,Parity.combine,
        flips,h.ne',hi,hj] <;> ring
  calc
    _ = 𝔼 a, 𝔼 s, A a s :=
      (expect_const univ_nonempty _).symm.trans (expect_congr rfl fun a _ ↦ he a)
    _ = _ := by rw [expect_comm]; simp only [he',expect_const univ_nonempty]

end

/-! ## Exact mean and second moment under the three Hamming weight laws -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "I" => Fin (aux k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "Big" => Bits (aux k + aux k)
local notation "Long" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Coin" => ((Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)) ×
  Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)

noncomputable def statistic (V : VRow) (G : ℤ → ℝ) (l : ℕ) :=
  𝔼 t ∈ layer l, expectation (fresh t) fun X ↦ G (mag (ComplementTable.phase k t (V X)))

def project (V : VRow) (i j : I) (u : Coin) :=
  ComplementTable.run k (pattern k i j) u.1 u.2 V

def result (V : VRow) (i j : I) (u : Coin) :=
  SecretGain.value k (project k V i j u)

theorem fixed (i j : I) (h : i < j) (s : Ks) (V : VRow) (G : ℤ → ℝ) :
    (𝔼 u, expectation (fresh s) (fun X ↦ G (result k V i j u s X))) =
      statistic k V G (height k (s i) (s j)) := by
  rw [NativePad.avg_prod]
  simp only [result,project,ComplementTable.output]
  let L := fun (t : Big) (X : Long) ↦ G (mag (ComplementTable.phase k t (V X)))
  refine (expect_congr (g := fun e ↦ expectation (fresh (key k (pattern k i j) e s))
    (L (key k (pattern k i j) e s))) rfl (fun e _ ↦ ?_)).trans ?_
  · exact ComplementTable.law k (pattern k i j) e s (L (key k (pattern k i j) e s))
  exact uniform_key k i j h s (fun t ↦ expectation (fresh t) (L t))

theorem weighted (i j : I) (h : i < j) (V : VRow) (G : ℤ → ℝ) (T : Bool → Bool → ℝ) :
    (𝔼 u, SecretGain.experiment k (fun s X ↦ T (s i) (s j) * G (result k V i j u s X))) =
      (T false false * statistic k V G (d-2) + T false true * statistic k V G d +
        T true false * statistic k V G d + T true true * statistic k V G (d+2)) / 4 := by
  simp only [SecretGain.experiment,expectation_const_mul]
  rw [expect_comm]
  simp only [← mul_expect,fixed k i j h]
  have hd : 2 ≤ d := by omega
  have h₁ : height k false false = d-2 := by simp [height]
  have h₂ : height k true false = d := by simp [height]; omega
  have h₃ : height k false true = d := by simp [height]; omega
  have h₄ : height k true true = d+2 := by simp [height]; omega
  simpa only [h₁,h₂,h₃,h₄] using!
    two k i j h (fun a b ↦ T a b * statistic k V G (height k a b))

noncomputable def mean (V : VRow) := statistic k V (fun g ↦ g)

noncomputable def square (V : VRow) := statistic k V (fun g ↦ (g:ℝ)^2)

noncomputable def contrast (V : VRow) :=
  (2*mean k V d - mean k V (d-2) - mean k V (d+2))/4

noncomputable def cost (V : VRow) :=
  (square k V (d-2) + 2*square k V d + square k V (d+2))/4

theorem signal (i j : I) (h : i < j) (V : VRow) :
    (𝔼 u, SecretGain.signal k i j (result k V i j u)) = contrast k V := by
  have ht := weighted k i j h V (fun g ↦ g) (fun a b ↦ (LevelAmplitude.sign (a ^^ b):ℝ))
  refine ht.trans ?_
  unfold contrast mean
  norm_num [LevelAmplitude.sign]
  ring

theorem energy (i j : I) (h : i < j) (V : VRow) :
    (𝔼 u, SecretGain.energy k (result k V i j u)) = cost k V := by
  have ht := weighted k i j h V (fun g ↦ (g:ℝ)^2) (fun _ _ ↦ 1)
  simp only [one_mul] at ht
  refine ht.trans ?_
  unfold cost square
  ring

end

/-! ## Fixing the extra mask and assigning the two copies -/

section

variable (k : ℕ)
local notation "I" => Fin (aux k)
local notation "Amt" z:arg => ((2^(width (FreeSet.index k)-6*z):ℕ):ℝ)
local notation "p₀" => ((modulus (FreeSet.index k)):ℝ)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Coin" => ((Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)) ×
  Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)

theorem triangle {A : Type} [Fintype A] (f : A → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  rw [abs_le']
  exact ⟨expect_le_expect fun _ _ ↦ le_abs_self _,
    (expect_neg_distrib _ _).symm.le.trans (expect_le_expect fun _ _ ↦ neg_le_abs _)⟩

variable (z : ℕ)

/-- One row circuit, evaluated on each of three ordinary Hamming layers. -/
def Better (m l : ℕ) :=
  ∃ V : VRow, ComplementTable.Size k V m ∧ p₀^2 ≤ (l:ℝ) * (2 * Amt z * |contrast k V| - cost k V)

theorem sufficient (hr : 1 ≤ rounds k) (P : Polynomial ℕ) {l : ℕ}
    (h : Better k z (P.eval k) l) : SecretGain.Better k z ((ComplementTable.work P).eval k) l := by
  obtain ⟨V,hv,he⟩ := h
  have hd := BinaryGate.many k hr
  let i : I := ⟨0,by omega⟩
  let j : I := ⟨1,hd⟩
  have hij : i < j := show 0 < (1:ℕ) by decide
  let f := fun u ↦ SecretGain.signal k i j (result k V i j u)
  have hs : |contrast k V| ≤ 𝔼 u, |f u| := (congrArg abs (signal k i j hij V)).symm.le.trans
    (triangle f)
  have hu := he.trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * Amt z)) (le_refl (cost k V)))
    (Nat.cast_nonneg _))
  rw [← energy k i j hij V,mul_expect,← expect_sub_distrib,mul_expect] at hu
  have hn : (univ : Finset (Coin)).Nonempty :=
    ⟨(finSumFinEquiv,0),mem_univ _⟩
  obtain ⟨u,_,hm⟩ := exists_le_of_le_expect hn hu
  exact ⟨i,j,project k V i j u,hij,ComplementTable.build k _ _ _ P hv,hm⟩

end

def Programs : Prop :=
  ∀ c : ℕ, ∃ P Q : Polynomial ℕ, ∀ᶠ k in atTop, Better k (Query.depth c k) (P.eval k) (Q.eval k)

theorem programs (h : Programs) : SecretGain.Programs := by
  intro c
  obtain ⟨P,Q,hp⟩ := h c
  refine ⟨ComplementTable.work P,Q,?_⟩
  filter_upwards [hp,FreeSet.growing.eventually (eventually_ge_atTop 1)] with k hk hr
  exact sufficient k _ hr P hk

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  SecretGain.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.WeightSlice
