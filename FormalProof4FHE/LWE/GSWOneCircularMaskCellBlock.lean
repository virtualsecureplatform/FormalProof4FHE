import FormalProof4FHE.LWE.GSWOneCircularMaskCellPin

/-! # A single ordinary body in a restricted hidden block -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate
  GSWStoredSecurityView GSWMixedStoredView GSWQuadraticPreimageGSW

variable {q n d l : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p) (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) d M
local notation "J" => jointLayout g n p

def source : ProbComp Raw := do
  let a ← $ᵗ Bits d
  let A ← $ᵗ Masks q d M
  let f ← ProbComp.sampleIID M χ
  return (A, vecMul (binaryEmbed a) A + internal e g p a + f)

def read (b : Bits l) (B : Masks q l M) (X : Raw) :=
  liftObserver g n p D (Restriction.extend e g p b B X)

noncomputable def value (b : Bits l) :=
  𝔼 B, score (source χ g p e) (read g p D e b B)

theorem full_score :
    score (real g n p χ) D = 𝔼 b, value χ g p D e b := by
  have h : evalDist (source χ g p e >>= Restriction.reduce e g p D) =
      evalDist (real g n p χ >>= D) := by
    simpa only [source,game,bind_assoc,pure_bind] using Restriction.full e g p χ D
  unfold score value
  rw [probOutput_congr rfl h.symm]
  unfold Restriction.reduce
  rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]
  rfl

variable (j : Fin l) (c : Fin (errorCount g n p)) (z : ZMod q)

def change : Masks q l M :=
  fun r u ↦ if r = j ∧ u = c then z * (J).weight c else 0

def perturb (x : ZMod q) (X : Raw) : Raw :=
  (X.1,X.2 - fun u ↦ if u = c then x else 0)

theorem clean (a : Bits d) (h : (J).coordinate c = some (e (.inr j))) :
    internal e g p a c = 0 := by
  revert h
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun u ↦ ?_) c
  · simp [internal,Layout.cross]
  intro h
  have he : (fullLayout g n).coordinate u = some (e (.inr j)) := by
    simpa only [jointLayout,Fin.addCases_right,fullLayout] using h
  have hz : Restriction.hidden (q := q) e a (e (.inr j)) = 0 := by simp [Restriction.hidden,join]
  simp [internal,Layout.cross,quadratic,he,dotProduct,mulVec,ite_mul,hz]

theorem translate (b : Bits l) (B : Masks q l M) (X : Raw)
    (h : (J).coordinate c = some (e (.inr j))) :
    read g p (fun Y ↦ D (modify g p c z Y)) e b B X =
      read g p D e b (B + change g p j c z)
        (perturb g p c (binaryEmbed b j * (z * (J).weight c)) X) := by
  have hm : masks e (X.1,B + change g p j c z) =
      masks e (X.1,B) + (MaskCell.shift g p {c} (fun _ ↦ z)).1 := by
    ext i u
    rw [Matrix.add_apply,entry]
    change join e (Fin M → ZMod q) (X.1,B + change g p j c z) i u =
      join e (Fin M → ZMod q) (X.1,B) i u + _
    obtain ⟨v,rfl⟩ := e.surjective i
    cases v with
    | inl i => simp [join,h]; rfl
    | inr i =>
      simp only [join,Equiv.coe_fn_mk,Equiv.symm_apply_apply,h,Option.some.injEq,e.injective.eq_iff,
        Sum.inr.injEq]
      change (B + change g p j c z) i u = B i u + _
      simp [change,eq_comm,and_comm]
  have hb : vecMul (binaryEmbed b) (change g p j c z) =
      fun u ↦ if u = c then binaryEmbed b j * (z * (J).weight c) else 0 := by
    funext u
    by_cases hu : u = c <;> simp [vecMul,dotProduct,change,hu,mul_ite]
  simp only [read,liftObserver,modify,readView_storeTranscript,Restriction.extend,
    perturb,hm,vecMul_add,hb]
  apply congrArg D
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · simp only [Prod.fst_add]
    abel
  · simp only [Prod.snd_add,MaskCell.bodies]
    abel

noncomputable def moved (b : Bits l) :=
  𝔼 B, score (source χ g p e) (fun X ↦
    read g p D e b B (perturb g p c (z * (J).weight c) X))

theorem move (b : Bits l) (h : (J).coordinate c = some (e (.inr j))) :
    value χ g p (fun Y ↦ D (modify g p c z Y)) e b =
      if b j then moved χ g p D e c z b else value χ g p D e b := by
  cases hb : b j
  · simp only [Bool.false_eq_true,ite_false,value]
    refine Fintype.expect_equiv (Equiv.addRight (change g p j c z)) _ _ fun B ↦ ?_
    have he : read g p (fun Y ↦ D (modify g p c z Y)) e b B =
        read g p D e b (B + change g p j c z) := by
      funext X
      rw [translate g p D e j c z b B X h]
      simp [binaryEmbed,hb,perturb,← Pi.zero_def]
    rw [he]
    rfl
  · simp only [ite_true,value,moved]
    refine Fintype.expect_equiv (Equiv.addRight (change g p j c z)) _ _ fun B ↦ ?_
    apply congrArg (score _)
    funext X
    rw [translate g p D e j c z b B X h]
    simp [binaryEmbed,hb]

noncomputable def difference :=
  𝔼 b, (value χ g p D e (Star.Pin.pin b j true) -
    moved χ g p D e c z (Star.Pin.pin b j true))

theorem twice (h : (J).coordinate c = some (e (.inr j))) :
    2 * (score (real g n p χ) D -
      score (real g n p χ) (fun X ↦ D (modify g p c z X))) =
        difference χ g p D e j c z := by
  rw [full_score χ g p D e,full_score χ g p _ e,← Finset.expect_sub_distrib,
    Star.Pin.halves _ j,difference]
  refine Finset.expect_congr rfl fun b _ ↦ ?_
  simp only [move χ g p D e j c z _ h,Star.Pin.pin,Function.update_self,
    Bool.false_eq_true,ite_false,ite_true,sub_self,zero_add]

def first (h : d < n) : Fin (n-d) := ⟨0,by omega⟩

def layout (h : d < n) (i : Fin n) : Fin d ⊕ Fin (n-d) ≃ Fin n :=
  let E := Prefix.splitAt h.le
  E.trans (Equiv.swap (E (.inr (first h))) i)

theorem selected (h : d < n) (i : Fin n) :
    layout h i (.inr (first h)) = i := by simp [layout]

theorem ordinary (h : d < n) (i : Fin n) (hi : (J).coordinate c = some i) (a : Bits d) :
    internal (layout h i) g p a c = 0 := by
  exact clean g p (layout h i) (first h) c a (by rw [selected,hi])

noncomputable def localGap (h : d < n) :=
  ((J).coordinate c).elim (0 : ℝ) fun i ↦
    difference χ g p D (layout h i) (first h) c z

theorem local_eq (h : d < n) :
    localGap χ g p D c z h = Star.Pin.difference χ g p D c z := by
  unfold localGap
  cases hi : (J).coordinate c with
  | none => simp [Star.Pin.difference,hi]
  | some i =>
    rw [← Star.Pin.twice]
    exact (twice χ g p D (layout h i) (first h) c z (by rw [selected,hi])).symm

variable [NeZero (errorCount g n p)]

noncomputable def gap (h : d < n) :=
  𝔼 c, 𝔼 z, localGap χ g p (observer g p D) c z h

theorem gap_eq (h : d < n) : gap χ g p D h = Star.Pin.gap χ g p D := by
  simp only [gap,local_eq,Star.Pin.gap]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

local instance count_pos (k : ℕ) : NeZero (count k) :=
  ⟨by unfold count errorCount publicSamples; omega⟩

variable (A : ∀ k, ViewObserver k) {P : Polynomial ℕ} {a m : ℕ → ℕ}

noncomputable def remaining (h : ∀ k, m k < dimension k) (k : ℕ) :=
  gap (fresh k) (native k) (publicSamples k) (A k) (h k)

theorem circular_iff (h : ∀ k, m k < dimension k) (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining A h k|) := by
  rw [Star.Pin.circular_iff A hd hl]
  simp only [remaining,gap_eq,Star.Pin.remaining]

theorem cubic_lt (k : ℕ) : Reorder.Block.cubic k < dimension k := by
  rw [← Flip.Original.size_eq]
  simp only [Flip.Original.size, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have h : Reorder.Block.cubic k ≤ (k+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 0 < (k+1)^5 := by positivity
  omega

theorem cubic_iff (hd : Small A P) (hl : HardAt a) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining A cubic_lt k|) :=
  circular_iff A cubic_lt hd hl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block
