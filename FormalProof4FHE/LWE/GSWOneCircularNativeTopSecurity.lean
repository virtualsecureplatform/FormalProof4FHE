import FormalProof4FHE.LWE.GSWOneCircularNativeDenseSecurity

/-! # All top gadget responses under ordinary cubic binary LWE -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeTop
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeShort (ratio price)
open NativeXor (Layout)
open NativeDense (encode label_eq mean exact_total)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## One square layout at cubic auxiliary dimension -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic (atRoot k)
local notation "R" => Nat.sqrt k
local notation "M" => Nat.sqrt (dimension k)

def free (i : ℕ) := Nat.sqrt (dimension i) - 1

theorem lower : R^5 ≤ M := by
  rw [Nat.le_sqrt,size_eq,← sq,← pow_mul,mul_comm 5 2,pow_mul]
  have h : R^2 ≤ k+1 := by rw [sq]; exact (Nat.sqrt_le _).trans (Nat.le_succ _)
  exact (Nat.pow_le_pow_left h _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem upper (hk : 3 ≤ R) : D ≤ 27*R^3 := by
  rw [cubic]
  calc
    _ ≤ (3*R)^3 := Nat.pow_le_pow_left (by unfold atRoot; omega) _
    _ = _ := by ring

theorem logarithm (hk : 3 ≤ R) :
    1+Real.log ((M:ℝ)^2+1) ≤ 13*R := by
  have hn : M^2+1 ≤ (R+1)^12 := by
    have h : M^2 ≤ N := by rw [sq]; exact Nat.sqrt_le _
    have h₀ : (k+1) ≤ (R+1)^2 := Nat.lt_succ_sqrt' k
    calc
      _ ≤ N+1 := Nat.add_le_add_right h _
      _ ≤ 2*((R+1)^2)^5+1 := by rw [size_eq]; gcongr
      _ ≤ 3*((R+1)^2)^5 := by
        have : 0 < ((R+1)^2)^5 := by positivity
        omega
      _ ≤ (R+1)^2*((R+1)^2)^5 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have he := Real.log_le_log (show 0 < (M:ℝ)^2+1 by positivity)
    (show (M:ℝ)^2+1 ≤ ((R:ℝ)+1)^12 by exact_mod_cast hn)
  rw [Real.log_pow] at he
  push_cast at he
  have hr : (3:ℝ) ≤ R := by exact_mod_cast hk
  linarith [Real.log_le_sub_one_of_pos (show 0 < (R:ℝ)+1 by positivity)]

theorem room (hk : 22464 ≤ R) :
    64*(D:ℝ)*(1+Real.log ((M:ℝ)^2+1)) ≤ M := by
  calc
    _ ≤ 64*(27*(R:ℝ)^3)*(13*R) := by
      have hd : (D:ℝ) ≤ 27*(R:ℝ)^3 := by exact_mod_cast upper k (by omega)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) (logarithm k (by omega))
        (add_nonneg zero_le_one (Real.log_nonneg (by nlinarith [sq_nonneg (M:ℝ)]))) (by positivity)
    _ = 22464*(R:ℝ)^4 := by ring
    _ ≤ (R:ℝ)^5 := by
      rw [show (R:ℝ)^5 = R*(R:ℝ)^4 by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ ≤ _ := by exact_mod_cast lower k

end

/-! ## A constant bound on the distance moment for one layout -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic (atRoot k)
local notation "R" => Nat.sqrt k
local notation "M" => Nat.sqrt (dimension k)

local notation "d₀" => free k
local notation "Seeds" => Fin 1 → Bits (free k)
local notation "Q" => (1*(free k+1)^2:ℕ)

theorem large (hk : 22464 ≤ R) : 16 ≤ M :=
  (show 16 ≤ R by omega).trans ((Nat.le_self_pow (by decide) _).trans (lower k))

theorem side (hk : 22464 ≤ R) : d₀+1 = M := by
  have := large k hk
  exact Nat.sub_add_cancel (by omega)

theorem layouts (hk : 22464 ≤ R) : Nonempty (Layout N 1 d₀) := by
  have he : Q ≤ N := by rw [side k hk,one_mul,sq]; exact Nat.sqrt_le _
  apply Function.Embedding.nonempty_of_card_le
  simpa [sq] using he

theorem mean_bound (hk : 22464 ≤ R) :
    (𝔼 u : Seeds, ratio N (NativeDense.radius u)^D) ≤
      Real.exp 2 * (2 + Real.exp 17) := by
  have hm : (16:ℝ) ≤ M := by exact_mod_cast large k hk
  have hs : (d₀:ℝ)+1 = M := by exact_mod_cast side k hk
  have hq : (Q:ℝ) = (M:ℝ)^2 := by rw [side k hk,one_mul,Nat.cast_pow]
  have hd : (D:ℝ) ≤ M := by
    have hh := Real.log_nonneg (show 1 ≤ (M:ℝ)^2+1 by nlinarith [sq_nonneg (M:ℝ)])
    nlinarith [room k hk,show (0:ℝ) ≤ D by positivity]
  have hE : (N:ℝ)+1 ≤ ((M:ℝ)+1)^2 := by
    exact_mod_cast (show N+1 ≤ (M+1)^2 from Nat.lt_succ_sqrt' N)
  refine (NativeBalance.padded («D» := D) (C := 1) (q := Q)
    (fun u : Seeds ↦ NativeDense.radius u) exact_total ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · push_cast
    rfl
  · rw [hq]
    nlinarith
  · rw [hs,Nat.cast_one,one_mul]
    exact hE
  · rw [hs,Nat.cast_one]
    linarith
  · rwa [hs]
  · rw [hq,hs,Nat.cast_one,one_mul]
    exact room k hk
  · rw [hq,one_mul]
    gcongr
  · rw [hs,show (1:ℝ)+16*1=17 by norm_num]
    refine mul_le_mul_of_nonneg_right (Real.exp_monotone ?_) (by positivity)
    rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
    linarith

end

/-! ## All top responses together with public and affine columns -/

section

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeXor (top)
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic (atRoot k)
local notation "R" => Nat.sqrt k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
local notation "row" i:arg => publicColumn (native k) (n := N) (p := publicSamples k) i
local notation "W" => Fin (width k)

theorem keep (hk : 1 ≤ k) {d : ℕ} (ι : Layout N 1 d) (i j : Fin N) :
    NativeXor.Keep k ι (levelRow k (i,j.succ) (top k)) := by
  by_cases h : i ∈ Set.range ι ∧ j ∈ Set.range ι
  · obtain ⟨⟨⟨a,x,y⟩,rfl⟩,⟨⟨b,u,v⟩,rfl⟩⟩ := h
    apply NativeXor.keep_top k ι hk
    exact ⟨a,x,y,u,v,rfl,by rw [Subsingleton.elim b a]⟩
  exact NativeXor.keep_exterior k ι i j _ (not_and_or.mp h)

/-- Equality of same-key public responses, linear terms,
diagonal products, and the top level for every ordered pair. -/
def Agrees (u v : Body) :=
  (∀ i, u (row i) = v (row i)) ∧
  (∀ (i : Fin N) (ℓ : W), u (levelRow k (i,0) ℓ) = v (levelRow k (i,0) ℓ)) ∧
  (∀ (i : Fin N) (ℓ : W), u (levelRow k (i,i.succ) ℓ) = v (levelRow k (i,i.succ) ℓ)) ∧
  (∀ i j : Fin N, u (levelRow k (i,j.succ) (top k)) = v (levelRow k (i,j.succ) (top k)))

def Reads (f : ViewObserver k) :=
  ∀ (A : Mask) (u v : Body), Agrees k u v → f (save (A,u)) = f (save (A,v))

theorem reads (hk : 1 ≤ k) {d : ℕ} (ι : Layout N 1 d)
    {f : ViewObserver k} (hf : Reads k f) : NativeXor.Reads k ι f := by
  intro A u v h
  exact hf A u v ⟨fun i ↦ h _ (NativeXor.keep_public k ι i),
    fun i l ↦ h _ (NativeXor.keep_linear k ι i l),
    fun i l ↦ h _ (NativeXor.keep_diagonal k ι i l),fun i j ↦ h _ (keep k hk ι i j)⟩

theorem described (hk : 22464 ≤ R) (f : ViewObserver k) (hf : Reads k f)
    {c : ℕ} (hc : Real.exp 2 * (2 + Real.exp 17) ≤ c) : NativeLift.DescribedAt k D f c := by
  obtain ⟨ι⟩ := layouts k hk
  have hx : 1 ≤ k := by have := Nat.sqrt_le_self k; omega
  refine NativeLift.parity_groups k ι (encode ι) (label_eq ι) f (reads k hx ι hf) ?_
  simp only [mean,Finset.expect_const Finset.univ_nonempty]
  exact (mean_bound k hk).trans hc

theorem family (hl : Hard cubic) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (h : ∀ᶠ i in atTop, Reads i (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2 * (2 + Real.exp 17))
  apply NativeLift.secure_at cubic fits hl P (Polynomial.C c) f hf
  filter_upwards [h,eventually_ge_atTop (22464*22464)] with i hi hk
  rw [Polynomial.eval_C]
  exact described i (Nat.le_sqrt.mpr hk) _ hi hc

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeTop
