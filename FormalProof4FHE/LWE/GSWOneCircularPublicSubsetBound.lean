import FormalProof4FHE.LWE.GSWOneCircularSubsetShiftBound
import FormalProof4FHE.LWE.GSWOneCircularHintExtractLabel
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBound

/-! # Public subset sums with fresh masks and correlated error translations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PublicSubset
open OracleComp
open scoped FormalProof4FHE ENNReal
open Finset
open TriangleCenter (yes)
open TicketShift (label)
open LeftoverHash (binarySubsetSum)
open IntervalCover (errors)

section

variable {q r m n c B : ℕ} [NeZero q] {I : Type} [Fintype I] [Nonempty I]
local notation "G" => ZMod q
local notation "V" => Fin n → ZMod q
local notation "Bits" => Fin m → Bool
local notation "Mask" => Fin m → Fin n → ZMod q
local notation "Extra" => Fin c → Fin n → ZMod q
local notation "Values" => Fin c → ZMod q
local notation "Tape" => Fin c → I
local notation "E" => Fin m → Fin (2*r+1)
local notation "Errors" => Fin m → ZMod q

/-! ## Uniform public mask extraction with an error label -/

noncomputable def unitLoss (q n size : ℕ) :=
  Real.sqrt ((q:ℝ) * q^n / size) / 2

/-- Extract a mask while retaining the error subset sum and the
entire mask table. The selector is embedded in the full column set. -/
theorem one (s : I → Bits) (hs : Function.Injective s) (f : I → G)
    (K : Mask → V × G → ProbComp Bool) :
    |(𝔼 A, 𝔼 z : I × (V), yes (K A (binarySubsetSum A (s z.1),f z.1))) -
      𝔼 A, 𝔼 z : I × (V), yes (K A (z.2,f z.1))| ≤ unitLoss q n (Fintype.card I) := by
  let H (A : Mask) (i : I) := binarySubsetSum A (s i)
  have hh : LeftoverHash.IsTwoUniversal (Mask) I (V) H :=
    fun _ _ h ↦ LeftoverHash.binarySubsetSum_isTwoUniversal _ _ (hs.ne h)
  have hu := HintExtract.side H hh f (fun v p ↦ K p.1 (p.2,v))
  simp only [NativePad.avg_prod,expect_const univ_nonempty]
  rw [expect_comm,expect_comm (ι := Mask) (κ := I)]
  simpa only [H,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,unitLoss] using hu

theorem columns (s : I → Bits) (hs : Function.Injective s) (f : I → G)
    (K : Mask → Extra → Values → ProbComp Bool) :
    |(𝔼 A, 𝔼 t : Tape,
      yes (K A (fun j ↦ binarySubsetSum A (s (t j))) (fun j ↦ f (t j)))) -
      𝔼 A, 𝔼 C, 𝔼 t : Tape, yes (K A C (fun j ↦ f (t j)))| ≤
      c * unitLoss q n (Fintype.card I) := by
  let L (_ : Fin c) (A : Mask) (z : I × (V)) := (binarySubsetSum A (s z.1),f z.1)
  let R (_ : Fin c) (_ : Mask) (z : I × (V)) := (z.2,f z.1)
  let F (A : Mask) (Y : Fin c → (V) × G) := K A (fun j ↦ (Y j).1) (fun j ↦ (Y j).2)
  have h := TicketShift.product yes L R (fun _ ↦ one s hs f) F
  have he (g : (Fin c → I × (V)) → ℝ) :
      (𝔼 t, g t) = 𝔼 C : Extra, 𝔼 a : Tape, g (fun j ↦ (a j,C j)) := by
    let e := Equiv.arrowProdEquivProdArrow (Fin c) (fun _ ↦ I) (fun _ ↦ V)
    rw [expect_comm (ι := Extra) (κ := Tape)]
    have ht := Fintype.expect_equiv e g (fun x ↦ g (e.symm x)) (fun t ↦ by simp)
    rwa [NativePad.avg_prod] at ht
  simpa only [he,L,R,F,expect_const univ_nonempty] using h

/-! ## The mask and error comparisons with common side information -/

noncomputable def gap (q r m n c B size : ℕ) :=
  c * unitLoss q n size + SubsetShift.error q r m c B size

/-- Replace the mask component by a fresh, independent table. Keep
the actual subset sums of the errors. The offsets may depend on both
mask tables but must be fixed before seeing the errors and selectors. -/
theorem shifted (hq : 2*r+1 ≤ q) (hr : 2*((m+1)*B) ≤ r)
    (s : I → Bits) (hs : Function.Injective s)
    (x : Mask → Extra → Fin m → ℤ) (y : Mask → Extra → Fin c → ℤ)
    (hx : ∀ A C j, (x A C j).natAbs ≤ B) (hy : ∀ A C j, (y A C j).natAbs ≤ B)
    (K : Mask → Extra → Errors → Values → ProbComp Bool) :
    |(𝔼 A, 𝔼 e : E, 𝔼 t : Tape, yes (K A (fun j ↦ binarySubsetSum A (s (t j)))
        (errors r e) (fun j ↦ label q e (s (t j))))) -
      𝔼 A, 𝔼 C, 𝔼 e : E, 𝔼 t : Tape, yes (K A C
        (errors r e + fun i ↦ (x A C i:G))
        (fun j ↦ label q e (s (t j)) + y A C j))| ≤
      gap q r m n c B (Fintype.card I) := by
  let mid := 𝔼 A, 𝔼 C, 𝔼 e : E, 𝔼 t : Tape,
    yes (K A C (errors r e) (fun j ↦ label q e (s (t j))))
  refine (abs_sub_le _ mid _).trans (add_le_add ?_ ?_)
  · have he : mid = 𝔼 e : E, 𝔼 A, 𝔼 C, 𝔼 t : Tape,
        yes (K A C (errors r e) (fun j ↦ label q e (s (t j)))) := by
      rw [expect_comm (ι := E) (κ := Mask)]
      exact expect_congr rfl fun A _ ↦ expect_comm _ _ _
    rw [he,expect_comm (ι := Mask) (κ := E),← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun e _ ↦ ?_)
    exact columns s hs (fun i ↦ label q e (s i)) (fun A C ↦ K A C (errors r e))
  · unfold mid
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun A _ ↦ ?_)
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun C _ ↦ ?_)
    exact SubsetShift.together hq hr s hs (x A C) (y A C) (hx A C) (hy A C) yes
      (fun _ ↦ ⟨ENNReal.toReal_nonneg,
        (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one⟩)
      (K A C)

/-! ## Accounting for the bounded retry sampler -/

theorem uniform {X : Type} [Fintype X] [Nonempty X] [SampleableType X] (F : X → ProbComp Bool) :
    yes (($ᵗ X) >>= F) = 𝔼 x, yes (F x) := by
  simp only [yes,BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

theorem draw (r : ℕ) (F : Errors → ProbComp Bool) :
    yes (ProbComp.sampleIID m (UniformInterval.draw q r) >>= F) =
      𝔼 e : Fin m → Fin (2*r+1), yes (F (errors r e)) := by
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq (IntervalCover.law r).symm F
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind] at h
  exact (congrArg ENNReal.toReal (probOutput_congr (rfl : true = true) h)).trans
    (uniform (fun e ↦ F (errors r e)))

theorem sampled (r t : ℕ) (F : Errors → ProbComp Bool) :
    |yes (ProbComp.sampleIID m (UniformInterval.sample q r t) >>= F) -
      𝔼 e : Fin m → Fin (2*r+1), yes (F (errors r e))| ≤ m * (1/2:ℝ)^t := by
  rw [← draw]
  simpa only [zero_add,yes] using IntervalCover.sampled r t 0 F

noncomputable def cost (q r m n c B size rounds : ℕ) :=
  m * (1/2:ℝ)^rounds + gap q r m n c B size

/-- Start with bounded-retry public errors. End with independent masks
and auxiliary uniform tickets. The side information contains every
original mask and every translated error. -/
theorem simulate (hq : 2*r+1 ≤ q) (hr : 2*((m+1)*B) ≤ r) (rounds : ℕ)
    [SampleableType I] (s : I → Bits) (hs : Function.Injective s)
    (x : Mask → Extra → Fin m → ℤ) (y : Mask → Extra → Fin c → ℤ)
    (hx : ∀ A C j, (x A C j).natAbs ≤ B) (hy : ∀ A C j, (y A C j).natAbs ≤ B)
    (K : Mask → Extra → Errors → Values → ProbComp Bool) :
    |(𝔼 A, yes (do
        let e ← ProbComp.sampleIID m (UniformInterval.sample q r rounds)
        let t ← $ᵗ Tape
        K A (fun j ↦ binarySubsetSum A (s (t j))) e (fun j ↦ binarySubsetSum e (s (t j))))) -
      𝔼 A, 𝔼 C, 𝔼 e : E, 𝔼 t : Tape, yes (K A C
        (errors r e + fun i ↦ (x A C i:G))
        (fun j ↦ label q e (s (t j)) + y A C j))| ≤
      cost q r m n c B (Fintype.card I) rounds := by
  have h := shifted hq hr s hs x y hx hy K
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ h)
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun A _ ↦ ?_)
  have ht := sampled r rounds (m := m) (q := q) (fun e ↦ do
    let t ← $ᵗ Tape
    K A (fun j ↦ binarySubsetSum A (s (t j))) e (fun j ↦ binarySubsetSum e (s (t j))))
  simpa only [uniform,label] using ht

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicSubset
