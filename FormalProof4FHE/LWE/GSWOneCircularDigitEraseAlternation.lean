import FormalProof4FHE.LWE.GSWOneCircularFirstSampleSecurity

/-! # Alternating response changes on one mask digit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitErase
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open DigitSlice (avg layer coefficient line)
open IntervalBits (frame mass)
open NativeDiagonal (energy probe)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Alternating changes to one response digit -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Obs" => HelperEntropy.Observation k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k

/-- Holding the mask fixed, adding the indicated power of two to this
response reverses the sign of the function. -/
def Alternates (c : Col) (j : ℕ) (F : Fun) :=
  ∀ (A : Mask) (y : Y), F (A,y + Pi.single c ((2:R)^j)) = -F (A,y)

def runAt (F : Fun) (c : Col) (X : Obs) (a : R) : ℝ :=
  F (X.1,X.2 + Pi.single c a)

noncomputable def wash (c : Col) (j : ℕ) (F : Fun) : Fun := fun X ↦
  avg k j (runAt k F c X) 0

noncomputable def part (c : Col) (j : ℕ) (F : Fun) : Fun :=
  wash k c (j+1) F - wash k c j F

theorem run_add (F : Fun) (c : Col) (A : Mask) (y : Y) (z a : R) :
    runAt k F c (A,y + Pi.single c z) a = runAt k F c (A,y) (z+a) := by
  simp [runAt,Pi.single_add,add_assoc]

theorem wash_move (F : Fun) (c : Col) (j : ℕ) (A : Mask) (y : Y) (z : R) :
    wash k c j F (A,y + Pi.single c z) = avg k j (runAt k F c (A,y)) z := by
  simp only [wash,avg,run_add,zero_add]

theorem at_part (F : Fun) (c : Col) (j : ℕ) (X : Obs) :
    part k c j F X = layer k j (runAt k F c X) 0 := rfl

theorem changes (F : Fun) (c : Col) (j : ℕ) : Alternates k c j (part k c j F) := by
  intro A y
  rw [part,Pi.sub_apply,wash_move,wash_move]
  simpa only [zero_add,layer,Pi.sub_apply,wash] using DigitSlice.anti k j (runAt k F c (A,y)) 0

theorem twice {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F)
    (A : Mask) (y : Y) (u : R) :
    F (A,y + Pi.single c ((2:R)^(j+1)*u)) = F (A,y) := by
  have hh (n : ℕ) : F (A,y + Pi.single c ((2:R)^(j+1)*(n:R))) = F (A,y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Pi.single_add,← add_assoc]
      have hp : (2:R)^(j+1) = 2^j + 2^j := by ring
      rw [show Pi.single c ((2:R)^(j+1)) = (Pi.single c ((2:R)^j) + Pi.single c ((2:R)^j) : Y)
        by rw [hp,Pi.single_add],← add_assoc,hf,hf,neg_neg,ih]
  simpa using hh u.val

theorem project {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F)
    (A : Mask) (y : Y) :
    layer k j (runAt k F c (A,y)) 0 = F (A,y) := by
  have hp (z : R) : avg k (j+1) (runAt k F c (A,y)) z = F (A,y+Pi.single c z) := by
    unfold avg
    simp only [runAt,Pi.single_add,← add_assoc,twice k hf,Finset.expect_const Finset.univ_nonempty]
  rw [DigitSlice.layer_half,hp,hp,zero_add,hf,Pi.single_zero,add_zero]
  ring

theorem integrated (F : Fun) (c : Col) (j : ℕ) (s : Ks) (v : Y) :
    mass k (part k c j F) s v = coefficient k F s c j v := by
  rw [coefficient,DigitSlice.identity,mass]
  simp only [at_part,layer,avg,line,mass,runAt,frame,add_assoc]
  rw [Finset.expect_sub_distrib]
  congr 1 <;> exact Finset.expect_comm _ _ _

theorem recovered {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F) (s : Ks) (v : Y) :
    mass k F s v = coefficient k F s c j v := by
  have he : part k c j F = F := by
    funext X
    exact project k hf X.1 X.2
  rw [← integrated,he]

end

/-! ## The signed test on a genuine mask and a binary variation -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "Replies" => Bits (dimension k) → Affine.Body k
local notation "price" h:arg => (1/2:ℝ)^h

/-- Fix a base mask. The first argument selects a response on this
mask. The second varies just one bit of the indicated mask column in
each row. -/
noncomputable def rect (F : Fun) (c : Col) (j : ℕ) (v : Replies) (A : Mask) (u : V) :=
  fun (s x : Ks) ↦ F (BitPlane.table k c j A u x,binaryEmbed s ᵥ* A + v s)

noncomputable def cost (F : Fun) (c : Col) (j : ℕ) (v : Replies) : ℝ :=
  𝔼 A, 𝔼 u, energy (rect k F c j v A u)

theorem word {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F)
    (v : Replies) (s : Ks) (A : Mask) :
    DigitSlice.weight k F s c j (frame k s (v s) A) =
      𝔼 u, probe s (rect k F c j v A u s) := by
  have he (x : Ks) :
      DigitSlice.slice k F c j (frame k s (v s) A) x =
        𝔼 u, rect k F c j v A u s x := by
    rw [frame,BitPlane.average_eq]
    exact Finset.expect_congr rfl fun u _ ↦ project k hf _ _
  unfold DigitSlice.weight
  simp only [he,probe,Finset.mul_expect]
  rw [Finset.expect_comm]

theorem square {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F)
    (v : Replies) :
    (∑ s, (mass k F s (v s))^2) ≤ cost k F c j v := by
  simp only [recovered k hf,coefficient,word k hf]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦
    HelperEntropy.square_mean Finset.univ_nonempty
      (fun A ↦ 𝔼 u, probe s (rect k F c j v A u s)))).trans ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  unfold energy
  rw [Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun s _ ↦ HelperEntropy.square_mean Finset.univ_nonempty _

theorem estimate {F : Fun} {c : Col} {j : ℕ} (hf : Alternates k c j F)
    {v : Replies} {δ : ℝ} (hd : 0 ≤ δ) (he : cost k F c j v ≤ δ^2 * Keys) :
    (𝔼 s, |mass k F s (v s)|) ≤ δ := by
  apply le_of_sq_le_sq _ hd
  refine (HelperEntropy.square_mean Finset.univ_nonempty _).trans ?_
  simp only [Fintype.expect_eq_sum_div_card,sq_abs]
  exact (div_le_iff₀ (by positivity : 0 < Keys)).mpr ((square k hf v).trans he)

def Controlled (F : Fun) (c : Col) (j h : ℕ) :=
  Alternates k c j F ∧ ∀ v : Replies, cost k F c j v ≤ (price h)^2 * Keys

def Rank (F : Fun) (c : Col) (j h : ℕ) :=
  ∃ b : ℕ, b + 2*h ≤ N ∧ ∀ v : Replies,
    (𝔼 A, 𝔼 u, ((Matrix.of (rect k F c j v A u)).rank : ℝ)) ≤ 2^b

theorem via_rank {F : Fun} (hu : ∀ X, |F X| ≤ 1) {c : Col} {j h : ℕ}
    (hf : Alternates k c j F) (hr : Rank k F c j h) :
    Controlled k F c j h := by
  obtain ⟨b,hb,he⟩ := hr
  refine ⟨hf,fun v ↦ le_trans ?_ ((he v).trans (BitPlane.room k hb))⟩
  exact Finset.expect_le_expect fun _ _ ↦ Finset.expect_le_expect fun _ _ ↦
    NativeDiagonal.energy_rank _ fun _ _ ↦ hu _

theorem via_energy {F : Fun} {c : Col} {j b h : ℕ} (hf : Alternates k c j F)
    (hj : j < W) (hb : b + 2*h ≤ N) (he : BitPlane.Flat k F c j (2^b)) :
    Controlled k F c j h := by
  refine ⟨hf,fun v ↦ le_trans ?_ (BitPlane.room k hb)⟩
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    Finset.expect_le Finset.univ_nonempty fun u _ ↦ he _ (BitPlane.varies k c hj A u)
      (fun s ↦ binaryEmbed s ᵥ* A + v s)

theorem mean {F : Fun} {c : Col} {j h : ℕ} (hc : Controlled k F c j h)
    (v : Replies) : (𝔼 s, |mass k F s (v s)|) ≤ price h :=
  estimate k hc.1 (by positivity) (hc.2 v)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitErase
