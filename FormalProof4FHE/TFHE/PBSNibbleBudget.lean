module
public import FormalProof4FHE.TFHE.PBSNibbleCells
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Nibble
open Triple.Dormant
open Merge (Frame)
open Response (Fixed attach)
open Hybrid (Registers)
variable (t : Twiddles) (k : Response.Fixed)
variable (f : Registers) (os : List Op) (o : Op) (W : SwitchMasks)
variable {ι : Type} [Fintype ι] (C : Cells) (J : Sites) (P : ι → ℕ)

open scoped Classical
def maskAt (b : Book) (W : SwitchMasks) := seen k (Hybrid.query b.regs o) W

def bill (F : Book → Vector → ℝ) (W : SwitchMasks) :=
  let b := replay t k f C os W
  flag (exposed J b os.length o) * F b (maskAt k o b W)

theorem pin (G : Book → SwitchMasks → ℝ) (hn : ∀ b V, 0 ≤ G b V) :
    (𝔼 V, G (replay t k f C os V) V) ≤
      ∑ g, 𝔼 V, G (replay t k f (patch C P g) os V) V := by
  rw [←Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun V _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun g =>
    G (replay t k f (patch C P g) os V) V) (fun _ _ => hn _ _)
    (Finset.mem_univ (actual t k f os V C P)))
  rw [follows]

theorem spend (hc : respects C J) (F : Book → Vector → ℝ) (hn : ∀ b v, 0 ≤ F b v) :
    (𝔼 V, bill t k f os o C J F V) ≤ 𝔼 V, 𝔼 v, F (replay t k f C os V) v := by
  refine le_trans (conditional t k f os o C J hc F).le ?_
  refine Finset.expect_le_expect fun V _ => mul_le_of_le_one_left
    (Finset.expect_nonneg fun _ _ => hn _ _) ?_
  unfold flag
  split <;> norm_num

theorem patched (hp : covers J P) (F : Book → Vector → ℝ) (hn : ∀ b v, 0 ≤ F b v) :
    (𝔼 V, bill t k f os o C J F V) ≤
      ∑ g, 𝔼 V, 𝔼 v, F (replay t k f (patch C P g) os V) v := by
  refine le_trans (pin t k f os C P (fun b V =>
    flag (exposed J b os.length o) * F b (maskAt k o b V))
      (fun _ _ => mul_nonneg (flag_nonneg _) (hn _ _))) ?_
  exact Finset.sum_le_sum fun g _ => spend t k f os o (patch C P g) J
    (respects_patch C J P hp g) F hn

theorem marginal (hp : covers J P) (F : Vector → ℝ) (hn : ∀ v, 0 ≤ F v) :
    (𝔼 V, bill t k f os o C J (fun _ => F) V) ≤
      (2048:ℝ)^Fintype.card ι * 𝔼 v, F v := by
  refine (patched t k f os o C J P hp (fun _ => F) (fun _ => hn)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.expect_const,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
end Circuit.Nibble
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
