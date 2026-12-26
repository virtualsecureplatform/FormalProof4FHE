import FormalProof4FHE.LWE.GSWOneCircularNativeParityFamily

/-! # Bounded residuals in a system of integer equations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)

/-! ## A bounded integer multiplier washes out in fresh responses -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))
variable (R t B : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => Reduction.loss m R t B

theorem noise (s : K) (Z : Raw) (F : Test) (v : Body)
    (h : ∀ j, (LatticeCrypto.centeredRepr (v j)).natAbs ≤ B) :
    |run µ s ((0,v) + Z) F - run µ s Z F| ≤ δ := by
  simp only [run,score,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun A ↦ ?_
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood R t B (binaryEmbed s ᵥ* A) v h (fun y ↦ F ((A,y) + Z)))
  simp only [PartialSearch.event] at ht
  have he (x : Body) : binaryEmbed s ᵥ* A + x + v = binaryEmbed s ᵥ* A + v + x :=
    add_right_comm _ _ _
  simp only [← add_assoc,Prod.mk_add_mk,add_zero,he]
  exact ht

theorem split_word (a : ℤ) (ha : a ≠ 0) (hb : a.natAbs ≤ B) (w : Q) :
    ∃ z r : Q, w = (a:Q)*z + r ∧ (LatticeCrypto.centeredRepr r).natAbs ≤ B := by
  let y := (w.val:ℤ)
  refine ⟨↑(y / a),↑(y % a),?_,(centeredRepr_intCast_natAbs_le _).trans ?_⟩
  · rw [add_comm,← Int.cast_mul,← Int.cast_add,Int.emod_add_mul_ediv]
    simp [y]
  · have h₁ := Int.emod_nonneg y ha
    have h₂ := Int.emod_lt y ha
    omega

theorem split_vector (a : ℤ) (ha : a ≠ 0) (hb : a.natAbs ≤ B) (w : Body) :
    ∃ z r : Body, w = (a:Q) • z + r ∧ ∀ j, (LatticeCrypto.centeredRepr (r j)).natAbs ≤ B := by
  choose z r he hr using fun j ↦ split_word B a ha hb (w j)
  exact ⟨z,r,funext he,hr⟩

theorem one_shift (s : K) (Z : Raw) (F : Test) (a : ℤ) (ha : a ≠ 0) (hb : a.natAbs ≤ B)
    (w : Body) :
    |(𝔼 v : Body, run µ s ((0,(a:Q) • v + w) + Z) F) -
      𝔼 v : Body, run µ s ((0,(a:Q) • v) + Z) F| ≤ δ := by
  obtain ⟨z,r,hw,hr⟩ := split_vector B a ha hb w
  have he : (𝔼 v : Body, run µ s ((0,(a:Q) • v) + Z) F) =
      𝔼 v : Body, run µ s ((0,(a:Q) • (v+z)) + Z) F :=
    (Fintype.expect_equiv (Equiv.addRight z) _ (fun v ↦ run µ s ((0,(a:Q) • v) + Z) F)
      fun _ ↦ rfl).symm
  rw [he]
  refine uniform_average _ _ fun v ↦ ?_
  rw [hw,← add_assoc,← smul_add]
  have hx : ((0,(a:Q) • (v+z) + r) : Raw) + Z = (0,r) + ((0,(a:Q) • (v+z)) + Z) := by
    simp only [← add_assoc,Prod.mk_add_mk,zero_add]
    rw [add_comm r]
  rw [hx]
  exact noise R t B s _ F _ hr

theorem randomize (s : K) (Z : Raw) (F : Test) (a : ℤ) (ha : a ≠ 0) (hb : a.natAbs ≤ B) :
    |(𝔼 v : Body, run µ s ((0,(a:Q) • v) + Z) F) - idealScore F| ≤ δ := by
  have he : (𝔼 w : Body, 𝔼 v : Body, run µ s ((0,(a:Q) • v + w) + Z) F) =
      idealScore F := by
    rw [Finset.expect_comm]
    have hh (v : Body) :
        (𝔼 w : Body, run µ s ((0,(a:Q) • v + w) + Z) F) = idealScore F := by
      rw [← NativePublic.all_random µ s Z]
      exact Fintype.expect_equiv (Equiv.addLeft ((a:Q) • v)) _ _ fun _ ↦ rfl
    simp only [hh,Finset.expect_const Finset.univ_nonempty]
  rw [abs_sub_comm,← he]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const
    (s := (Finset.univ : Finset Body)) Finset.univ_nonempty
    (𝔼 v : Body, run µ s ((0,(a:Q) • v) + Z) F)]
  exact uniform_average _ _ (one_shift R t B s Z F a ha hb)

end

/-! ## Simultaneous linear equations of the binary secret -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))
variable (R t B : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => Reduction.loss m R t B

variable {r : ℕ}
local notation "Coins" => Fin r → Fin m → ZMod q

structure Form (n : ℕ) where
  row : Fin n → ℤ
  value : ℤ

def residual (f : Form n) (s : K) : ℤ := f.value - binaryEmbed s ⬝ᵥ f.row

def slide (f : Form n) (v : Body) : Raw :=
  ((fun i j ↦ (f.row i:Q) * v j),(f.value:Q) • v)

omit [NeZero q] in
theorem phase (f : Form n) (s : K) (v : Body) :
    offset s (slide f v) = (residual f s:Q) • v := by
  funext j
  simp only [NativeParity.offset,slide,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vecMul,dotProduct]
  rw [Int.cast_sub,sub_mul,Int.cast_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,mul_assoc]
  simp [binaryEmbed]

omit [NeZero q] in
theorem offset_add (s : K) (X Y : Raw) :
    offset s (X+Y) = offset s X + offset s Y := by
  simp only [NativeParity.offset,Prod.fst_add,Prod.snd_add,vecMul_add]
  abel

theorem slide_run (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test) (f : Form n) (v : Body) :
    run χ s (slide f v + Z) F = run χ s ((0,(residual f s:Q) • v) + Z) F := by
  rw [offset_run χ s (slide f v + Z),offset_run χ s ((0,_) + Z),offset_add,offset_add,phase]
  simp [NativeParity.offset]

def total (f : Fin r → Form n) (V : Coins) : Raw := ∑ i, slide (f i) (V i)

theorem matched (χ : ProbComp Q) (s : K) (Z : Raw) (F : Test)
    (f : Fin r → Form n) (h : ∀ i, residual (f i) s = 0) (V : Coins) :
    run χ s (total f V + Z) F = run χ s Z F := by
  have hp (S : Finset (Fin r)) :
      run χ s ((∑ i ∈ S, slide (f i) (V i)) + Z) F = run χ s Z F := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,add_assoc,slide_run,h i]
      rw [Int.cast_zero,zero_smul,show ((0,0) : Raw) = 0 from rfl,zero_add,ih]
  exact hp _

def rest (f : Fin r → Form n) (i : Fin r) (V : Coins) : Raw :=
  ∑ j ∈ Finset.univ.erase i, slide (f j) (V j)

omit [NeZero q] in
theorem total_update (f : Fin r → Form n) (i : Fin r) (V : Coins) (v : Body) :
    total f (Function.update V i v) = slide (f i) v + rest f i V := by
  rw [total,← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
  refine congrArg (_+·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem mismatch (s : K) (Z : Raw) (F : Test) (f : Fin r → Form n) (i : Fin r)
    (ha : residual (f i) s ≠ 0) (hb : (residual (f i) s).natAbs ≤ B) :
    |(𝔼 V : Coins, run µ s (total f V + Z) F) - idealScore F| ≤ δ := by
  rw [← NativeColumn.update_mean i (fun V ↦ run µ s (total f V + Z) F)]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const
    (s := (Finset.univ : Finset Coins)) Finset.univ_nonempty (idealScore F)]
  refine uniform_average _ _ fun V ↦ ?_
  simp only [total_update,add_assoc,slide_run]
  exact randomize R t B s (rest f i V + Z) F _ ha hb

end

/-! ## Selecting sets of secrets with simultaneous affine equalities -/

section

variable {n m q : ℕ} [NeZero q]
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))
variable (R t B : ℕ)
local notation "µ" => UniformInterval.sample q R t
local notation "δ" => Reduction.loss m R t B

variable {r : ℕ}
local notation "Coins" => Fin r → Fin m → ZMod q

/-- Membership is certified by a system of integer equations. For each point
outside the event, at least one failed equation has a small residual. -/
def Cell (P : K → Prop) := ∃ (l : ℕ) (f : Fin l → Form n),
  (∀ s, P s → ∀ i, residual (f i) s = 0) ∧
  (∀ s, ¬P s → ∃ i, residual (f i) s ≠ 0 ∧ (residual (f i) s).natAbs ≤ B)

noncomputable def bias (s : K) (Z : Raw) (F : Test) := run µ s Z F - idealScore F

theorem selected (s : K) (Z : Raw) (F : Test) (f : Fin r → Form n) (P : Prop)
    (hp : P → ∀ i, residual (f i) s = 0)
    (hn : ¬P → ∃ i, residual (f i) s ≠ 0 ∧ (residual (f i) s).natAbs ≤ B) :
    |(𝔼 V : Coins, bias R t s (total f V + Z) F) -
      (if P then bias R t s Z F else 0)| ≤ δ := by
  simp only [bias,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  split
  next h =>
    simp only [matched µ s Z F f (hp h),Finset.expect_const Finset.univ_nonempty,sub_self,
      abs_zero]
    unfold Reduction.loss
    positivity
  next h =>
    obtain ⟨i,ha,hb⟩ := hn h
    rw [sub_zero]
    exact mismatch R t B s Z F f i ha hb

theorem cell_bound (P : K → Prop) (hP : Cell B P) (Z : K → Raw) (F : Test) {ε : ℝ}
    (h : ∀ X, |𝔼 s, bias R t s (X + Z s) F| ≤ ε) :
    |𝔼 s, if P s then bias R t s (Z s) F else 0| ≤ δ + ε := by
  obtain ⟨l,f,hp,hn⟩ := hP
  let g := fun s (V : Fin l → Body) ↦ bias R t s (total f V + Z s) F
  have hs := uniform_average (fun s ↦ 𝔼 V, g s V)
    (fun s ↦ if P s then bias R t s (Z s) F else 0)
    (fun s ↦ selected R t B s (Z s) F f (P s) (hp s) (hn s))
  have ht : |𝔼 s, 𝔼 V, g s V| ≤ ε := by
    rw [Finset.expect_comm]
    exact (Finset.abs_expect_le _ _).trans
      (Finset.expect_le Finset.univ_nonempty fun V _ ↦ h (total f V))
  rw [abs_sub_comm] at hs
  have hh := abs_sub_le (𝔼 s, if P s then bias R t s (Z s) F else 0) (𝔼 s, 𝔼 V, g s V) 0
  simp only [sub_zero] at hh
  exact hh.trans (add_le_add hs ht)

theorem label_bound {I : Type} [Fintype I] (L : K → I) (hL : ∀ i, Cell B (fun s ↦ L s = i))
    (Z : K → Raw) (F : I → Test) {ε : ℝ}
    (h : ∀ i X, |𝔼 s, bias R t s (X + Z s) (F i)| ≤ ε) :
    |𝔼 s, bias R t s (Z s) (F (L s))| ≤ (Fintype.card I:ℝ)*(δ + ε) := by
  have he (s : K) : bias R t s (Z s) (F (L s)) =
      ∑ i, if L s = i then bias R t s (Z s) (F i) else 0 := by simp
  simp only [he,Finset.expect_sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ cell_bound R t B _ (hL i) Z (F i) (h i)).trans ?_
  simp [mul_add]

theorem one_form (f : Form n) (hb : ∀ s, (residual f s).natAbs ≤ B) :
    Cell B (fun s ↦ residual f s = 0) := by
  exact ⟨1,fun _ ↦ f,fun _ h _ ↦ h,fun s h ↦ ⟨0,h,hb s⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
