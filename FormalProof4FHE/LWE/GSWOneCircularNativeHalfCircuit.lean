import FormalProof4FHE.LWE.GSWOneCircularNativeHalfBatch

/-! # The public division step uses a polynomial circuit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)
open Recycle (rows encode mix recycle pack)
open NativePublic (bump)

/-! ## Rotating a word and dropping its low bit use only wires -/

section

variable {q : ℕ} [NeZero q]
local notation "H" => q / 2
variable (R : ℕ)

variable {n m : ℕ}

variable {X : Type} {T : Signals X} {w a : ℕ} {f : X → ZMod q}

omit [NeZero q] in
theorem even_of_width (hq : q = 2^w) (hw : 0 < w) : q = 2 * H ∧ H = 2^(w-1) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [hq,hl,pow_succ,Nat.mul_div_cancel _ (by decide),mul_comm]
  exact ⟨rfl,rfl⟩

theorem half_has (hq : q = 2^w) (hf : Has T w f a) :
    Has T w (fun x ↦ half (f x)) a := by
  refine ((hf.parallel (Builds.constant T false)).series
    (n := 0) (Builds.wires ?_)).budget (by omega)
  rintro _ ⟨i,rfl⟩
  have hv (x : X) : (half (f x)).val = (f x).val / 2 :=
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (f x).val_lt)
  by_cases hi : i.val+1 < w
  · refine Or.inl ⟨⟨i.val+1,hi⟩,?_⟩
    funext x
    simp only [word,BitVec.getLsbD_ofNat,hv,decide_eq_true i.isLt,decide_eq_true hi,
      Bool.true_and,Nat.testBit_div_two]
  refine Or.inr (Set.mem_singleton_iff.mpr ?_)
  funext x
  have h₀ := (f x).val_lt.trans_le (hq.le.trans (Nat.pow_le_pow_right (by decide) (by omega :
    w ≤ i.val+1)))
  simp only [word,BitVec.getLsbD_ofNat,hv,decide_eq_true i.isLt,Bool.true_and,
    Nat.testBit_div_two,Nat.testBit_lt_two_pow h₀]

theorem rotate_has (hq : q = 2^w) (hw : 0 < w) (hf : Has T w f a) :
    Has T w (fun x ↦ rotate (f x)) a := by
  refine (hf.series (n := 0) (Builds.wires ?_)).budget (by omega)
  rintro _ ⟨i,rfl⟩
  obtain ⟨he,ht⟩ := even_of_width hq hw
  have hv (x : X) : (f x).val / 2 < 2^(w-1) := by
    have := (f x).val_lt
    omega
  by_cases hi : i.val < w-1
  · have hx : i.val+1 < w := by omega
    refine ⟨⟨i.val+1,hx⟩,?_⟩
    funext x
    simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,decide_eq_true hx,Bool.true_and,
      val_rotate he,ht,add_comm ((f x).val/2),Nat.testBit_two_pow_mul_add _ (hv x),hi,ite_true,
      Nat.testBit_div_two]
  refine ⟨⟨0,hw⟩,?_⟩
  funext x
  have h₁ : (low (f x)).testBit 0 = (f x).val.testBit 0 := by
    simp [low,Nat.testBit_zero]
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true i.isLt,decide_eq_true hw,Bool.true_and,
    val_rotate he,ht,add_comm ((f x).val/2),Nat.testBit_two_pow_mul_add _ (hv x),ite_eq_right hi,
    show i.val-(w-1) = 0 by omega,h₁]

end

/-! ## Linear growth of the circuit size under iteration -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "highBit" => ((q / 2 : ℕ) : ZMod q)
local notation "coin" => ($ᵗ Bool)
variable (R : ℕ)

variable {n m : ℕ}
local notation "Pos" => Fin m
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool

variable {w r : ℕ}
local notation "wire" => batch q n m w

def cost (n m w : ℕ) := (n+1)*m*w*(adder w + adder w)

theorem halve_size (hq : q = 2^w) (hw : 0 < w) (j : Pos) (b h : Bool) :
    BatchSize wire w (halve R j b h) (adder w + adder w) := by
  constructor
  · intro i c
    by_cases hc : c = j
    · subst c
      simp only [halve,roll_at]
      exact (rotate_has hq hw (input.mask i j)).budget (Nat.zero_le _)
    simp only [halve,roll_ne _ _ hc]
    exact (input.mask i c).budget (Nat.zero_le _)
  intro c
  by_cases hc : c = j
  · subst c
    let z := (if b then (R:Q) else 0) - (R:Q) + (if h then highBit else 0)
    have hz (x : Q) : addTop h (reduce R b x) = half (x + (R:Q)) + z := by
      cases h <;> simp [z,addTop,reduce] <;> abel
    simp only [halve,Function.update_self,hz]
    exact (plus hq (half_has hq (plus hq (input.body j) (constant (R:Q))))
      (constant z)).budget (by omega)
  simp only [halve,Function.update_of_ne hc]
  exact (input.body c).budget (Nat.zero_le _)

theorem step_size (hq : q = 2^w) (hw : 0 < w) (j : Pos) (F : Test)
    (hf : Mixture wire F r) :
    Mixture wire (applyStep R j F) (cost n m w + r) := by
  let tape : ProbComp (Bool × Bool) := do
    let b ← coin
    let h ← coin
    return (b,h)
  have he : applyStep R j F = fun X ↦ tape >>= fun t ↦ F (halve R j t.1 t.2 X) := by
    funext X
    simp only [applyStep,tape,bind_assoc,LawfulMonad.pure_bind]
  rw [he]
  exact IntervalCover.Circuit.randomized tape (fun t ↦ halve R j t.1 t.2) F
    (fun t ↦ bundle (halve_size R hq hw j t.1 t.2)) hf

omit [NeZero q] in
theorem after_size (hq : q = 2^w) (j : Pos) (u : Q) (F : Test)
    (hf : Mixture wire F r) :
    Mixture wire (after F j u) (cost n m w + r) := by
  have hh : BatchSize wire w (fun X ↦ X + bump j u) (adder w + adder w) := by
    constructor
    · intro i x
      simp only [bump,Prod.fst_add,add_zero]
      exact (input.mask i x).budget (Nat.zero_le _)
    intro x
    exact (plus hq (input.body x) (constant ((bump j u : Raw).2 x))).budget (by omega)
  have h := IntervalCover.Circuit.randomized (pure () : ProbComp Unit)
    (fun _ X ↦ X + bump j u) F (fun _ ↦ bundle hh) hf
  simp only [LawfulMonad.pure_bind] at h
  exact h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHalf
