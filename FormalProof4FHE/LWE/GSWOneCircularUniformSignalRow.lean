import FormalProof4FHE.LWE.GSWOneCircularRoundingTailSecurity
import FormalProof4FHE.LWE.GSWOneCircularLevelBitSecurity

/-! # A uniform query from one independent encrypted bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.UniformSignal
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux)
open RefreshStep (liftBit value)
open PublicRefresh (row)
open BoundedMoment

open RefreshTrace (vary)

/-! ## Mixing an independent bit with a uniform half interval -/

section
variable {q : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "turn" => Fin (q/2)

def rotation (b : Bool) (r : turn) : R := liftBit q b + (r.val:R)

omit [NeZero q] in
theorem rotated (hq : q = 2*(q/2)) (b : Bool) (r : turn) :
    (rotation b r).val = (if b then q/2 else 0) + r.val := by
  have := r.isLt
  cases b
  · simp only [rotation,liftBit,Bool.false_eq_true,↓reduceIte,zero_add,
      ZMod.val_natCast_of_lt (by omega : r.val < q)]
  simp only [rotation,liftBit,↓reduceIte,← Nat.cast_add,
    ZMod.val_natCast_of_lt (by omega : q/2 + r.val < q)]

theorem rotations (hq : q = 2*(q/2)) (G : R → ℝ) :
    (𝔼 b, 𝔼 r, G (rotation b r)) = 𝔼 y, G y := by
  let f := fun z : Bool × turn ↦ rotation z.1 z.2
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card,hq.symm]⟩
    rintro ⟨b,r⟩ ⟨c,t⟩ he
    have hh := congrArg ZMod.val he
    simp only [f,rotated hq] at hh
    have hr := r.isLt
    have ht := t.isLt
    cases b <;> cases c <;> simp at hh ⊢ <;> omega
  rw [← NativePad.avg_prod (fun z : Bool × turn ↦ G (f z))]
  exact Fintype.expect_equiv (Equiv.ofBijective f hb) _ _ fun _ ↦ rfl

def left (r : turn) : ℝ := if r.val < 3*(q/128) then 1 else 0
def edge (r : turn) : ℝ := left r + left r.rev

theorem left_mean (hq : q = 128*(q/128)) :
    (𝔼 r : turn, left r) ≤ 3/64 := by
  have hp := NeZero.pos q
  have hh : (univ.filter (fun r : turn ↦ r.val < 3*(q/128))).card ≤ 3*(q/128) := by
    refine le_trans (b := (range (3*(q/128))).card) ?_ (card_range _).le
    exact card_le_card_of_injOn Fin.val (fun _ hr ↦ mem_range.mpr (mem_filter.mp hr).2)
      (fun _ _ _ _ he ↦ Fin.ext he)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  simp only [left,sum_boole]
  rw [div_le_div_iff₀ (by exact_mod_cast show 0 < q/2 by omega) (by norm_num)]
  exact_mod_cast (show (univ.filter (fun r : turn ↦ r.val < 3*(q/128))).card * 64 ≤
    3*(q/2) by omega)

theorem edge_mean (hq : q = 128*(q/128)) :
    (𝔼 r : turn, edge r) ≤ 3/32 := by
  have he : (𝔼 r : turn, left r.rev) = 𝔼 r : turn, left r :=
    Fintype.expect_equiv Fin.revPerm _ _ fun _ ↦ rfl
  unfold edge
  rw [expect_add_distrib,he]
  linarith only [left_mean hq]

end

/-! ## A uniform row from a randomized fresh bit and the other helper rows -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "p" => modulus (FreeSet.index k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E" => WideCenter.radius k
local notation "mag" => LatticeCrypto.centeredRepr

variable {v : ℕ} [NeZero v]

variable {l : ℕ}

variable {u : ℕ} [NeZero u]
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
variable {m : ℕ}
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k))
local notation "spin" => Fin (modulus (FreeSet.index k)/2)

theorem vary_law (s : Ks) (c : Col) (a : A₀) (H : Tr → ℝ) :
    (expectation (fresh s) fun X ↦ H (vary k s c a X)) = expectation (fresh s) H := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight (AverageRefresh.patch k c a)) _ _ fun A ↦ ?_
  exact congrArg (expectation errs) (funext fun f ↦ congrArg H (AverageRefresh.draw_eq k s c a A f))

theorem averages (s : Ks) (c : Col) (H : Tr → ℝ) :
    expectation (fresh s) H =
      expectation (fresh s) (fun X ↦ 𝔼 a, H (vary k s c a X)) := by
  rw [AverageRefresh.exchange]
  simp only [vary_law,expect_const univ_nonempty]

theorem phase (s : Ks) (c : Col) {X : Tr} (hx : X ∈ support (fresh s)) :
    (mag (value s (row k c X))).natAbs ≤ E := by
  simp [Tangent.Twin.fixed] at hx
  obtain ⟨A,f,hf,rfl⟩ := hx
  have he := TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf c
  simp only [value,PublicRefresh.row,Pi.add_apply,vecMul,add_sub_cancel_left]
  simp only [UniformInterval.draw,support_map,Set.mem_image] at he
  obtain ⟨r,_,hr⟩ := he
  rw [← hr]
  exact UniformInterval.value_centered_bound _ _ _

def translate (r : spin) (Y : Row) : Row := (Y.1,Y.2 + (r.val:R))

def mix (s : Ks) (Y : Row) (a : A₀) (z : R) : Row :=
  (Y.1+a,Y.2 + binaryEmbed s ⬝ᵥ a + z)

theorem read (s : Ks) (c : Col) (X : Tr) (a : A₀) (b : Bool) (r : spin) :
    translate k r (row k c (BitScale.input k {c} b (vary k s c a X))) =
      mix k s (row k c X) a (rotation b r) := by
  rw [PublicRefresh.initial,vary,PublicRefresh.read]
  simp only [translate,mix,SmudgedRow.exactRow,Prod.fst_add,Prod.snd_add,rotation,add_assoc]

theorem uniform (hp : p = 2*(p/2)) (s : Ks) (Y : Row) (F : Row → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 r, F (mix k s Y a (rotation b r))) = 𝔼 Z, F Z := by
  have he (a : A₀) : (𝔼 b, 𝔼 r, F (mix k s Y a (rotation b r))) =
      𝔼 z, F (Y.1+a,z) := by
    rw [rotations hp (fun z ↦ F (mix k s Y a z))]
    exact Fintype.expect_equiv (Equiv.addLeft (Y.2 + binaryEmbed s ⬝ᵥ a)) _ _ fun _ ↦ rfl
  rw [NativePad.avg_prod F]
  simp only [he]
  exact Fintype.expect_equiv (Equiv.addLeft Y.1) _ _ fun _ ↦ rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.UniformSignal
