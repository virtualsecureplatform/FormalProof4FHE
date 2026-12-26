import FormalProof4FHE.LWE.GSWOneCircularNativePublicSwitch

/-! # A single public column for the complete GSW layout -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePublic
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

/-! ## A telescope with deterministic translations of the prefix -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))

def front (t : ℕ) (v : Body) : Raw := (0,fun x ↦ if x.val < t then v x else 0)

def shift (Z : Raw) (F : Test) : Test := fun X ↦ F (X+Z)

omit [NeZero q] in
theorem front_succ (j : Pos) (v : Body) (u : Q) :
    bump j u + front j.val v = (front (j.val+1) (Function.update v j u) : Raw) := by
  refine Prod.ext (zero_add _) (funext fun x ↦ ?_)
  by_cases hx : x = j
  · subst x
    simp [bump,front]
  have ht : x.val < j.val+1 ↔ x.val < j.val := by
    have : x.val ≠ j.val := fun h ↦ hx (Fin.ext h)
    omega
  simp only [front,ht]
  simp [bump,hx]

noncomputable def stage (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) (t : ℕ) :=
  𝔼 v : Body, run χ s (front t v + R) F

theorem interval (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) (j : Pos) :
    stage χ s R F j.val - stage χ s R F (j.val+1) =
      𝔼 v : Body, 𝔼 u : Q, gap χ s R (shift (front j.val v) F) j u := by
  have he (v : Body) (u : Q) :
      gap χ s R (shift (front j.val v) F) j u =
        run χ s (front j.val v + R) F -
          run χ s (front (j.val+1) (Function.update v j u) + R) F := by
    simp only [gap,run,shift,← front_succ,add_assoc,add_comm R]
  simp only [he,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,stage]
  rw [NativeColumn.update_mean j (fun z ↦ run χ s (front (j.val+1) z + R) F)]

theorem telescope (χ : ProbComp Q) (s : K) (R : Raw) (F : Test) :
    run χ s R F - idealScore F =
      ∑ j : Pos, 𝔼 v : Body, 𝔼 u : Q, gap χ s R (shift (front j.val v) F) j u := by
  have h₀ : stage χ s R F 0 = run χ s R F := by
    have hz (v : Body) : (front 0 v : Raw) = 0 := by
      refine Prod.ext rfl (funext fun j ↦ ?_)
      simp [front]
    simp only [stage,hz,zero_add,Finset.expect_const Finset.univ_nonempty]
  have h₁ : stage χ s R F m = idealScore F := by
    have hz (v : Body) : (front m v : Raw) = (0,v) := by
      refine Prod.ext rfl (funext fun j ↦ ?_)
      simp [front]
    simp only [stage,hz,all_random]
  have he := Finset.sum_range_sub' (stage χ s R F) m
  rw [← Fin.sum_univ_eq_sum_range,h₀,h₁] at he
  rw [← he]
  exact Finset.sum_congr rfl fun j _ ↦ interval χ s R F j

end

/-! ## One fixed column controls the full batch distance -/

section

variable {n m q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Body" => Fin m → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n m
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Ix" => Equiv.Perm (Fin m)
local notation "idealScore" => score ($ᵗ (BatchTranscript (ZMod q) n m))

noncomputable def difference (χ : ProbComp Q) (R : K → Raw) (a : Pos) (F : Test) :=
  𝔼 s, 𝔼 u : Q, gap χ s (R s) F a u

theorem change_target (χ : ProbComp Q) (R : K → Raw) (F : Test)
    (a j : Pos) (i : Fin n) (Z : Bool → Raw)
    (hz : ∀ s, permute (Equiv.swap a j) (R s) + Z (s i) = R s) :
    difference χ R j F =
      2 * 𝔼 b, 𝔼 v : Body, difference χ R a (move (Equiv.swap a j) (offset i b v + Z b) F) := by
  unfold difference
  have exchange {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : I → J → L → ℝ) :
      (𝔼 i, 𝔼 j, 𝔼 l, f i j l) = 𝔼 l, 𝔼 i, 𝔼 j, f i j l := by
    conv_lhs => arg 2; ext i; rw [Finset.expect_comm]
    rw [Finset.expect_comm]
  rw [exchange]
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [exchange,Finset.mul_expect]
  exact Finset.expect_congr rfl fun u _ ↦ (switch_gap χ s (R s) F a j u i Z (hz s)).symm

theorem summed (χ : ProbComp Q) (R : K → Raw) (F : Test) :
    (𝔼 s, run χ s (R s) F) - idealScore F =
      ∑ j : Pos, 𝔼 v : Body, difference χ R j (shift (front j.val v) F) := by
  have he (s : K) := telescope χ s (R s) F
  conv_lhs =>
    rhs
    rw [← Finset.expect_const (ι := K) Finset.univ_nonempty (idealScore F)]
  rw [← Finset.expect_sub_distrib]
  simp_rw [he]
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _

theorem comparison (χ : ProbComp Q) (R : K → Raw) (F : Test)
    (a : Pos) (i : Pos → Fin n) (Z : Pos → Bool → Raw)
    (hz : ∀ j s, permute (Equiv.swap a j) (R s) + Z j (s (i j)) = R s) :
    ∃ (π : Ix) (Y : Raw),
      |(𝔼 s, run χ s (R s) F) - idealScore F| ≤
        (2*(m:ℝ)) * |difference χ R a (move π Y F)| := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ
    (fun t : Ix × Raw ↦ |difference χ R a (move t.1 t.2 F)|) Finset.univ_nonempty
  refine ⟨x.1,x.2,?_⟩
  rw [summed,mul_comm 2,mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _
    (2 * |difference χ R a (move x.1 x.2 F)|) ?_).trans_eq (by simp)
  intro j _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  rw [change_target χ R _ a j (i j) (Z j) (hz j),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  unfold move shift
  simp only [add_assoc]
  exact hx (Equiv.swap a j,offset (i j) b v + (Z j b + front j.val z)) (Finset.mem_univ _)

end

/-! ## Only one control bit is needed to swap a public column -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "Col" => Fin (count k)
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "mark" => stamp (native k) (publicSamples k)

open NativePad (field mark_stamp field_public markBatch message)

def owner (j : Col) : Fin N :=
  match field k j with
  | some (i,_) => i
  | none => ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (dimension_ge k)⟩

def correction (a : Fin pub) (j : Col) (b : Bool) : Obs :=
  let Z := mark (fun _ ↦ b)
  Z - permute (Equiv.swap (row a) j) Z

theorem same_field (j : Col) (s : Ks) (t : Option (Fin N)) :
    NativePad.mark k (message k (fun _ ↦ s (owner k j))) t j =
      NativePad.mark k (message k s) t j := by
  unfold NativePad.mark owner
  cases h : field k j with
  | none => rfl
  | some x => rcases x with ⟨i,v,l⟩; rfl

theorem correct_at (a : Fin pub) (j : Col) (s : Ks) (t : Option (Fin N)) (x : Col) :
    let π := Equiv.swap (row a) j
    let f := NativePad.mark k (message k s) t
    let h := NativePad.mark k (message k (fun _ ↦ s (owner k j))) t
    f (π x) + (h x - h (π x)) = f x := by
  dsimp only
  have hp (r : Ks) : NativePad.mark k (message k r) t (row a) = 0 := by
    simp [NativePad.mark,field_public]
  by_cases ha : x = row a
  · subst x
    rw [Equiv.swap_apply_left,hp,hp,same_field]
    abel
  by_cases hj : x = j
  · subst x
    rw [Equiv.swap_apply_right,hp,hp,same_field]
    abel
  rw [Equiv.swap_apply_of_ne_of_ne ha hj]
  abel

theorem correct (a : Fin pub) (j : Col) (s : Ks) :
    permute (Equiv.swap (row a) j) (mark s) + correction k a j (s (owner k j)) = mark s := by
  simp only [correction,← mark_stamp]
  refine Prod.ext ?_ (funext fun x ↦ correct_at k a j s none x)
  ext i x
  exact correct_at k a j s (some i) x

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePublic
