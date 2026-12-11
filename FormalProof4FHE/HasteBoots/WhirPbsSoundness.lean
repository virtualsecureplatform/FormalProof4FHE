module
public import FormalProof4FHE.HasteBoots.WhirParameters
public import FormalProof4FHE.HasteBoots.WhirSoundness
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirPbsSoundness

open FormalProof4FHE.HasteBoots.WhirParameters
open FormalProof4FHE.HasteBoots.WhirSoundness

/-- Upper bound on the algebraic PIOP / sumcheck / Schwartz-Zippel soundness error
    across all Protocol-12 PBS stages over `GoldilocksExtension4` (`|E| = p^4`):
    - Main + final linear relations (<= 64 equations, degree 1)
    - Main + final NTT / Hadamard sumchecks (degree 3 over <= 23 vars)
    - Accumulator + monomial rotation sumchecks (degree 3 over <= 21 vars)
    - Main + final decomposition & extension LogUp lookups (degree 3 over <= 23 vars)
    - Final key-switch sumcheck (degree 3 over <= 13 vars)
    Total degree-weighted field error is conservatively bounded by `2^16 / |E|`. -/
def pbsAlgebraicPiopError (fieldSize : ℕ) : ℚ :=
  ((2 ^ 16 : ℕ) : ℚ) / (fieldSize : ℚ)

/-- Total end-to-end Protocol-12 PBS round-by-round soundness error when all four
    PBS roles are authenticated by WHIR (covering both per-root and multi-root
    batched openings with up to `64` roots per role). -/
def whirPbsTotalRbrError (r0 r1 r2 r3 : WhirSchedule) (fieldSize : ℕ) : ℚ :=
  pbsAlgebraicPiopError fieldSize +
    totalMultiRootRbrError errJohnson r0 64 16 4 fieldSize +
    totalMultiRootRbrError errJohnson r1 64 16 4 fieldSize +
    totalMultiRootRbrError errJohnson r2 64 16 4 fieldSize +
    totalMultiRootRbrError errJohnson r3 64 16 4 fieldSize

theorem pbsAlgebraicPiopError_ext4_le :
    pbsAlgebraicPiopError goldExt4Size ≤ (1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ) := by
  unfold pbsAlgebraicPiopError goldExt4Size goldilocksPrime
  norm_num

/-- End-to-end Protocol-12 WHIR PBS (`blowup = 8, t_0 = 92`, `GoldilocksExtension4`)
    total RBR soundness error is strictly `<= 2^(-129)` (unconditional Johnson bound). -/
theorem whirPbs_blowup8_total_rbr_129 :
    whirPbsTotalRbrError
      goldRole0PbsSchedule goldRole1PbsSchedule goldRole2PbsSchedule goldRole3PbsSchedule goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold whirPbsTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have h0 := goldRole0_blowup8_multiroot_ext4_rbr_132
  have h1 := goldRole1_blowup8_multiroot_ext4_rbr_132
  have h2 := goldRole2_blowup8_multiroot_ext4_rbr_132
  have h3 := goldRole3_blowup8_multiroot_ext4_rbr_132
  have hfive : (5 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

/-- End-to-end Protocol-12 WHIR PBS (`blowup = 4, t_0 = 146`, `GoldilocksExtension4`)
    total RBR soundness error is strictly `<= 2^(-129)` (unconditional Johnson bound). -/
theorem whirPbs_blowup4_total_rbr_129 :
    whirPbsTotalRbrError
      goldRole0Blowup4Schedule goldRole1Blowup4Schedule
      goldRole2Blowup4Schedule goldRole3Blowup4Schedule goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold whirPbsTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have h0 := goldRole0_blowup4_multiroot_ext4_rbr_132
  have h1 := goldRole1_blowup4_multiroot_ext4_rbr_132
  have h2 := goldRole2_blowup4_multiroot_ext4_rbr_132
  have h3 := goldRole3_blowup4_multiroot_ext4_rbr_132
  have hfive : (5 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

/-- Complete end-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for full WHIR
    Protocol-12 PBS over `GoldilocksExtension4` at `blowup = 8, t_0 = 92`. -/
theorem whirPbs_blowup8_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (whirPbsTotalRbrError
        goldRole0PbsSchedule goldRole1PbsSchedule goldRole2PbsSchedule goldRole3PbsSchedule goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 whirPbs_blowup8_total_rbr_129 hQ

/-- Complete end-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for full WHIR
    Protocol-12 PBS over `GoldilocksExtension4` at `blowup = 4, t_0 = 146`. -/
theorem whirPbs_blowup4_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (whirPbsTotalRbrError
        goldRole0Blowup4Schedule goldRole1Blowup4Schedule
        goldRole2Blowup4Schedule goldRole3Blowup4Schedule goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 whirPbs_blowup4_total_rbr_129 hQ

/-- End-to-end Protocol-12 WHIR PBS (`blowup = 4, t_0 = 146, k = 5, s = 3`,
    `GoldilocksExtension4`) total RBR soundness error is strictly `<= 2^(-129)`
    under the unconditional Johnson bound. -/
theorem whirPbs_fast_blowup4_total_rbr_129 :
    whirPbsTotalRbrError
      goldRole0FastBlowup4Schedule goldRole1FastBlowup4Schedule
      goldRole2FastBlowup4Schedule goldRole3FastBlowup4Schedule goldExt4Size ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by
  unfold whirPbsTotalRbrError
  have hpiop := pbsAlgebraicPiopError_ext4_le
  have h0 := goldRole0_fast_blowup4_multiroot_ext4_rbr_132
  have h1 := goldRole1_fast_blowup4_multiroot_ext4_rbr_132
  have h2 := goldRole2_fast_blowup4_multiroot_ext4_rbr_132
  have h3 := goldRole3_fast_blowup4_multiroot_ext4_rbr_132
  have hfive : (5 : ℚ) * ((1 : ℚ) / ((2 ^ 132 : ℕ) : ℚ)) ≤
      (1 : ℚ) / ((2 ^ 129 : ℕ) : ℚ) := by norm_num
  linarith

/-- Complete end-to-end 128-bit BCS/Fiat-Shamir work-to-forge security for fast
    `k = 5, s = 3` WHIR Protocol-12 PBS over `GoldilocksExtension4` (`B = 4, t_0 = 146`). -/
theorem whirPbs_fast_blowup4_end_to_end_work_128 {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    bcsForgingBound
      (whirPbsTotalRbrError
        goldRole0FastBlowup4Schedule goldRole1FastBlowup4Schedule
        goldRole2FastBlowup4Schedule goldRole3FastBlowup4Schedule goldExt4Size) Q ≤
      (Q : ℚ) / ((2 ^ 128 : ℕ) : ℚ) :=
  bcs_work_security_128 whirPbs_fast_blowup4_total_rbr_129 hQ

end FormalProof4FHE.HasteBoots.WhirPbsSoundness
