module
public import FormalProof4FHE.HasteBoots.HayateRounds
public import FormalProof4FHE.HasteBoots.HayateQuery
public import FormalProof4FHE.HasteBoots.WhirFoldTransfer

@[expose] public section
/-!
# Pulling a low-degree candidate back through one HayateBoots fold

The source word has 2^(b+k) symbols. A query tests a single folded
symbol on a domain of size 2^b. If the target lacks a close preimage,
either a scalar challenge was exceptional or the accepting positions
are sparse on this smaller domain. The exceptional sets are independent
of the subsequent target, including for the zero-fold round.
-/
namespace FormalProof4FHE.HasteBoots.HayateFold

open WhirParameters WhirClassicalRounds WhirCosetEvaluation WhirAgreement
open WhirCosetFold (Block)
open WhirFoldTransfer (vertices blocks blocks_iff needed sample close recover_close)
open NativeFields Protocol16VirtualAndQromSecurity HayateRounds LiftWhirAndGkr
open Polynomial Quantum HayateReplay HayateFiatShamir
open scoped Classical ENNReal
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

variable {b k d n : ℕ} {agr : ℚ}

structure Params (b k d : ℕ) (agr : ℚ) where
  check : Checked (2^(b+k)) (2^(d+k)) agr
  width : b+k ≤ 21
  pos : 0 < b+k

theorem sizes (prof : Protocol16BlowupProfile) (pq lift : Bool) :
    let s := schedule prof pq lift
    ∀ i : Fin s.numRounds, 0 < s.roundDomainBits i ∧ s.roundDomainBits i ≤ 21 ∧
      factor s i ≤ 4 ∧ 0 ≤ round7AgreementUpper (s.roundLogInvRate i) := by
  cases prof <;> cases pq <;> cases lift <;> decide +kernel

def params (prof : Protocol16BlowupProfile) (pq lift : Bool)
    (i : Fin (schedule prof pq lift).numRounds) :
    let s := schedule prof pq lift
    Params (indexBits s i) (factor s i) (s.roundVars i - factor s i)
      (round7AgreementUpper (s.roundLogInvRate i)) := by
  let s := schedule prof pq lift
  have hb : indexBits s i + factor s i = s.roundDomainBits i :=
    Nat.sub_add_cancel ((coverage prof pq lift).2 i).1
  have hd : s.roundVars i - factor s i + factor s i = s.roundVars i :=
    Nat.sub_add_cancel (((coverage prof pq lift).1 i).1)
  have hs := sizes prof pq lift i
  refine ⟨?_, hb.le.trans hs.2.1, hs.1.trans_le hb.ge⟩
  rw [hb, hd]
  exact checked prof pq lift i ⟨0, Nat.succ_pos _⟩

def cost (bits : ℕ) : ℕ := (2^bits)^2 * 2^32

theorem cost_eq (bits : ℕ) : cost bits = 2^(2*bits+32) := by
  rw [cost, ← pow_mul, ← pow_add, Nat.mul_comm bits 2]

theorem cost_le (width : n ≤ 21) : cost n ≤ 2^74 := by
  rw [cost_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sextic : WhirParameters.goldExt4Size ≤ Fintype.card HayateGoldSix.K :=
  le_trans (by decide +kernel : WhirParameters.goldExt4Size ≤ 2^383) HayateGoldSix.size.1.le

variable {F : Type} [Field F] [Fintype F] [CharP F goldilocksModulus]

/-- Arbitrary affine row combinations on domains of up to 2^21 symbols. -/
theorem rows {R : Type} [Fintype R] {a β l : ℕ}
    (hc : WhirParameters.goldExt4Size ≤ Fintype.card F)
    (width : a+β ≤ 21) (c : Checked (2^(a+β)) l agr)
    (xs : Fin (2^(a+β)) → F) (distinct : Function.Injective xs)
    (offset : Fin (2^(a+β)) → F) (v : R → Fin (2^(a+β)) → F) :
    ∃ exc : Finset (R → F),
      (exc.card : ℚ) / Fintype.card (R → F) ≤ errBeyondJohnson a β (Fintype.card F) ∧
      ∀ t ∉ exc, ∀ p : F[X], p.natDegree < l →
        c.cert.A ≤ (matchesAt xs (offset + mix v t) p).card →
        ∃ y : F[X], ∃ u : R → F[X], y.natDegree < l ∧ (∀ j, (u j).natDegree < l) ∧
          p = y + mix u t ∧ ∀ i, i ∈ matchesAt xs (offset + mix v t) p ↔
            y.eval (xs i) = offset i ∧ ∀ j, (u j).eval (xs i) = v j i := by
  have enough := (cost_le width).trans
    ((by decide +kernel : 2^74 ≤ WhirParameters.goldExt4Size).trans hc)
  have bd := adjusted (c.line hc xs distinct) enough offset v
  refine ⟨Finset.univ.filter (rowBad (code xs (l-1) c.cert.A) offset v),?_,?_⟩
  · rw [errBeyondJohnson, ← cost_eq, div_le_div_iff₀ (by positivity) (by positivity),
      mul_comm _ (Fintype.card (R → F) : ℚ)]
    exact_mod_cast bd
  intro t ht p dp size
  have ok : ¬ rowBad (code xs (l-1) c.cert.A) offset v t :=
    fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ka := (numeric c.cert).1.1
  have hk := c.cert.degree
  obtain ⟨y,u,dy,du,e,m⟩ := affine_full xs offset v distinct (show l-1 < c.cert.A by omega)
    t ok p (by omega) size
  exact ⟨y,u,by omega,fun j => by have := du j; omega,e,m⟩

namespace Params
variable (p : Params b k d agr)

abbrev minHits := p.check.cert.A

theorem lower : 2^(d+k) ≤ p.minHits := (numeric p.check.cert).1.1

theorem positive : 0 < p.minHits := lt_of_lt_of_le (by positivity) p.lower

include p in
theorem fits : b+k ≤ 64 := p.width.trans (by decide)

def relation (w : F) := code (domain (w^(2^k)) b) (2^d-1) (blocks p.minHits k)

theorem line (hc : WhirParameters.goldExt4Size ≤ Fintype.card F)
    {w : F} (two : (2:F) ≠ 0) (half : w^(2^(b+k-1)) = -1) :
    Line (p.relation w) (cost (b+k)-1) := by
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two p.fits p.pos half
  exact WhirFoldTransfer.compressed p.fits half
    full (WhirCosetEvaluation.injective two p.fits p.pos half)
    (needed p.lower) ((blocks_iff p.positive).mp le_rfl) (p.check.line hc _ full)

omit [CharP F goldilocksModulus] in
theorem far {w : F} (two : (2:F) ≠ 0) (half : w^(2^(b+k-1)) = -1)
    (v : Fin (2^b) → Block F k) (α : Fin k → F)
    (clean : α ∉ tensorBad (p.relation w) k (vertices (inverses w k) v))
    (target : ℕ → F) (miss : ¬ close w d p.minHits v α target) :
    ((sample w d v α target).card : ℚ) / 2^b ≤ agr := by
  have lt : (sample w d v α target).card * 2^k < p.minHits := by
    by_contra! h
    exact miss (recover_close (WhirFoldTransfer.extract two p.fits p.pos half
      (needed p.lower) v α clean target ((blocks_iff p.positive).mpr h)) h)
  refine le_trans ?_ p.check.cert.fraction
  push_cast
  rw [pow_add (2:ℚ), div_le_div_iff₀ (by positivity) (by positivity),
    ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt.le) (by positivity)

/-- Uniform independent folding challenges. The failure budget is
    k times the geometric term at the original domain size. -/
theorem independent (hc : WhirParameters.goldExt4Size ≤ Fintype.card F)
    {w : F} (two : (2:F) ≠ 0) (half : w^(2^(b+k-1)) = -1)
    (v : Fin (2^b) → Block F k) :
    ∃ exc : Finset (Fin k → F), exc.card * Fintype.card F ≤
      k * cost (b+k) * Fintype.card F ^ k ∧
    ∀ α ∉ exc, ∀ target, ¬ close w d p.minHits v α target →
      ((sample w d v α target).card : ℚ) / 2^b ≤ agr := by
  have h := tensor_bound (p.line hc two half) k (vertices (inverses w k) v)
  exact ⟨_, h.trans (by gcongr; omega), fun α hn => p.far two half v α hn⟩

end Params

end
end FormalProof4FHE.HasteBoots.HayateFold
