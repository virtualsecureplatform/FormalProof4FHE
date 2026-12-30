import FormalProof4FHE.LWE.GSWOneCircularSparsePhaseSecurity

/-! # Affine input encodings and a two-bit output -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)
open FreeSet (aux)

open FirstMask (draw)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (error)

/-! ## Affine input encodings and the mixed difference of a binary gate -/

section
local notation "Plain" => Bool × Bool

def flip (r : Plain) : Equiv.Perm Plain where
  toFun x := (x.1 ^^ r.1,x.2 ^^ r.2)
  invFun x := (x.1 ^^ r.1,x.2 ^^ r.2)
  left_inv x := by simp
  right_inv x := by simp

theorem commute (r x : Plain) : flip r x = flip x r := by
  simp only [flip,Equiv.coe_fn_mk]
  rw [Bool.xor_comm x.1,Bool.xor_comm x.2]

variable {A : Type} [AddCommGroup A]

def cross (g : Plain → A) :=
  g (true,true) - g (true,false) - g (false,true) + g (false,false)

def orient (r : Plain) (x : A) := if r.1 ^^ r.2 then -x else x

theorem sign (r : Plain) (g : Plain → A) :
    cross (g ∘ flip r) = orient r (cross g) := by
  rcases r with ⟨r,u⟩
  cases r <;> cases u <;> simp [cross,flip,orient] <;> abel

theorem twice (r : Plain) (x : A) : orient r (orient r x) = x := by
  unfold orient
  split <;> simp

theorem difference (r : Plain) (x y : A) :
    orient r (x-y) = orient r x - orient r y := by
  unfold orient
  split <;> abel

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Gate" => (Bool × Bool) → ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool

def bits (i j : I) (s : Ks) : Plain := (s i,s j)

def phase (s : Ks) (Y : Row) : R := Y.2 - binaryEmbed s ⬝ᵥ Y.1

def affine (i j : I) (G : Gate) : Row :=
  (Pi.single i (G (false,false) - G (true,false)) +
   Pi.single j (G (false,false) - G (false,true)),G (false,false))

theorem linear (i j : I) (G : Gate) (s : Ks) :
    phase k s (affine k i j G) =
      G (bits k i j s) - cross G * binaryEmbed s i * binaryEmbed s j := by
  rw [phase,affine,dotProduct_add,dotProduct_single,dotProduct_single]
  cases hi : s i <;> cases hj : s j <;>
    simp [bits,cross,binaryEmbed,hi,hj]
  abel

theorem line (i j : I) (G : Gate) (s : Ks) (h : cross G = 0) :
    phase k s (affine k i j G) = G (bits k i j s) := by
  rw [linear,h,zero_mul,zero_mul,sub_zero]

def Target (G : Gate) := cross G = -((2:R)^b)

theorem product (i j : I) {G : Gate} (h : Target k G) (r : Plain) (s : Ks) :
    cross (G ∘ flip r) * binaryEmbed s i * binaryEmbed s j = orient r (OnePairPhase.target k i j s) := by
  rw [sign,show cross G = _ from h]
  unfold orient OnePairPhase.target
  split <;> ring

end

/-! ## Translating ordinary LWE to an affine encoding of masked bits -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "errors" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "I" => Fin (aux k)
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Plain" => Bool × Bool
local notation "Encode" => (Bool × Bool) → Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

def Linear (L : Encode) := ∀ c, cross (fun x ↦ L x c) = 0

def code (i j : I) (L : Encode) (r : Plain) (c : Col) :=
  affine k i j ((fun x ↦ L x c) ∘ flip r)

def shift (i j : I) (L : Encode) (r : Plain) : Tr :=
  (Matrix.of fun u c ↦ (code k i j L r c).1 u,fun c ↦ (code k i j L r c).2)

def encrypt (L : Encode) (x : Plain) (X : Tr) : Tr := (X.1,X.2 + L x)

theorem offset (i j : I) {L : Encode} (hl : Linear k L) (r : Plain) (s : Ks) :
    PhaseBatch.phase k s (shift k i j L r) = L (flip r (bits k i j s)) := by
  funext c
  have he : cross ((fun x ↦ L x c) ∘ flip r) = 0 := by
    rw [sign,show cross (fun x ↦ L x c) = 0 from hl c]
    unfold orient
    split <;> simp
  exact line k i j _ s he

theorem apply (i j : I) {L : Encode} (hl : Linear k L) (r : Plain) (s : Ks) (A : As) (f : Ys) :
    draw s f A + shift k i j L r =
      encrypt k L (flip r (bits k i j s)) (draw s f (A + (shift k i j L r).1)) := by
  rw [PhaseBatch.response,offset k i j hl]
  apply Prod.ext
  · rfl
  simp only [FirstMask.draw,encrypt,sub_add_cancel,add_assoc]

theorem law (i j : I) {L : Encode} (hl : Linear k L) (r : Plain) (s : Ks) (K : Tr → ℝ) :
    (expectation (trial s) fun X ↦ K (X + shift k i j L r)) =
      expectation (trial s) fun X ↦ K (encrypt k L (flip r (bits k i j s)) X) := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Equiv.addRight (shift k i j L r).1) _ _ fun A ↦ ?_
  exact congrArg (expectation errors) (funext fun f ↦ congrArg K (apply k i j hl r s A f))

end

/-! ## Removing the affine output terms without increasing the error -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "D" => WideCenter.room k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Gate" => (Bool × Bool) → ZMod (modulus (FreeSet.index k))
local notation "Plain" => Bool × Bool
local notation "Encode" => (Bool × Bool) → Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))

def post (i j : I) (G : Gate) (r : Plain) (Y : Row) :=
  orient r (Y - affine k i j (G ∘ flip r))

theorem remove (s : Ks) (Y V : Row) (r : Plain) :
    phase k s (orient r (Y - V)) = orient r (phase k s Y - phase k s V) := by
  unfold phase orient
  split <;> simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,
    dotProduct_neg,dotProduct_sub] <;> abel

theorem residual (i j : I) {G : Gate} (h : Target k G) (r : Plain) (s : Ks) (Y : Row) :
    phase k s (post k i j G r Y) - OnePairPhase.target k i j s =
      orient r (phase k s Y - G (flip r (bits k i j s))) := by
  rw [post,remove,linear,product k i j h,difference,difference,twice]
  rw [Function.comp_apply,difference]
  abel

def Correct (s : Ks) (Y : Row) (x : R) :=
  B + (LatticeCrypto.centeredRepr (phase k s Y - x)).natAbs ≤ D

theorem good (i j : I) {G : Gate} (h : Target k G) (r : Plain) (s : Ks) (Y : Row) :
    OnePairPhase.Good k i j s (post k i j G r Y) ↔
      Correct k s Y (G (flip r (bits k i j s))) := by
  change B + (LatticeCrypto.centeredRepr (phase k s (post k i j G r Y) -
    OnePairPhase.target k i j s)).natAbs ≤ D ↔ _
  rw [residual k i j h,Correct]
  unfold orient
  split
  · rw [LatticeCrypto.centeredRepr_natAbs_neg]
  rfl

def compile (i j : I) (L : Encode) (G : Gate) (r : Plain) (U : Map) (X : Tr) : Row :=
  post k i j G r (U (X + shift k i j L r))

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryGate
