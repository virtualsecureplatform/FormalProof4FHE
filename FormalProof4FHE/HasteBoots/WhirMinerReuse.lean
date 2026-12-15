module
public import FormalProof4FHE.HasteBoots.WhirNonceReuse
public import FormalProof4FHE.HasteBoots.WhirMinedCase

@[expose] public section
/-! A local sufficient condition for nonce mining, with no restriction
on the total number of distinct cases. -/
namespace FormalProof4FHE.HasteBoots.WhirMinerReuse
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case)
open WhirPreludeCases (logs)
open WhirAdaptiveNonce (Plan)
open WhirAdaptiveNonceBudget (choices)
open WhirScaledSelection (fee)
open WhirSeededNonce (prepare setup)
open WhirJointQueries (Seed)
open WhirMinedCase (failed attempts)
open scoped Classical
noncomputable section

def allowance (c : Case) := Nat.log 256 (2^58 / max 1 (fee c))

theorem fits (c : Case) : 256^(allowance c) * fee c ≤ 2^58 := by
  have old : WhirCompactSelection.charge c ≤ 4096 := by
    unfold WhirCompactSelection.charge
    split
    · split
      · cases c.pow18 <;> decide
      · exact le_rfl
    · decide
  have bound : max 1 (fee c) ≤ 2^58 := max_le (by decide)
    ((WhirScaledSelection.old c).trans ((Nat.mul_le_mul_right _ old).trans (by decide)))
  have pos : 0 < max 1 (fee c) := by omega
  have nz := (Nat.div_pos bound pos).ne'
  exact (Nat.mul_le_mul_left _ (le_max_right 1 (fee c))).trans
    ((Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 256 nz))

theorem allows {c : Case} {k q : ℕ} {hard : Bool} (ok : WhirScaledPool.eligible q hard c)
    (size : 256^k * WhirScaledPrice.units q hard ≤ 2^58) : k ≤ allowance c := by
  have pos : 0 < max 1 (fee c) := by omega
  apply Nat.le_log_of_pow_le (by decide : 1 < 256)
  apply (Nat.le_div_iff_mul_le pos).mpr
  exact (Nat.mul_le_mul_left _ (max_le (by unfold WhirScaledPrice.units; omega)
    (WhirScaledPool.each ok))).trans size

theorem one_byte {c : Case} (ok : WhirScaledPool.eligible (2^38) false c) :
    1 ≤ allowance c := allows ok (by decide +kernel)

theorem two_bytes {c : Case} (ok : WhirScaledPool.eligible (2^30) false c) :
    2 ≤ allowance c := allows ok (by decide +kernel)

theorem three_bytes {c : Case} (ok : WhirScaledPool.eligible (2^22) false c) :
    3 ≤ allowance c := allows ok (by decide +kernel)

def check {B : Type} (u : OracleProgram.Program B) (plan : B → Plan) (q : Trace → ℕ) :=
  ∀ c ∈ choices u plan q, ∀ r ∈ logs (c.withMode true).verifier,
    WhirNonceReuse.limited u plan q c r (allowance c)

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

theorem prefix_risk (q : Trace → ℕ)
    (ok : check (prepare p tr) (setup mode pick) q) :
    law (failed p tr mode pick (attempts p tr q)) ≤ 1 / 2^80 :=
  WhirMinedCase.prefix_risk p tr mode pick q
    (WhirNonceReuse.budget _ _ _ allowance (fun c _ => fits c) ok)

theorem lifetime (fuel : World → ℕ)
    (ok : check (prepare p tr) (setup mode pick) (fun _ => 2^64)) :
    law (failed p tr mode pick fuel) ≤ 1 / 2^80 := by
  refine (measure_mono (WhirMinedCase.subset p tr mode pick fuel)).trans ?_
  rw [WhirSeededNonce.exact]
  exact (WhirAdaptiveNonceBudget.bound _ _ _).trans
    (WhirNonceReuse.budget _ _ _ allowance (fun c _ => fits c) ok)

end
end FormalProof4FHE.HasteBoots.WhirMinerReuse
