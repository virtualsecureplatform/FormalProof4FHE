module
public import FormalProof4FHE.HasteBoots.HayatePurification
public import VCVio.Quantum.Oracle.Compressed.Consistency

@[expose] public section
/-!
# One prescribed log at the final measurement

For each visible output the verifier has a list of hash inputs and
claimed answers. Compare testing those equalities on the true random
function and on the compressed database. The cost depends only on the
number of distinct inputs. Repetitions and inconsistent logs are allowed.
-/
namespace FormalProof4FHE.HasteBoots.HayateConsistency

open NativeRootMessage (Digest)
open HayateSide (Memory)
open HayateWave (Wave mass amp cut)
open HayatePurification (Hash embed factor)
open HayateAverage (mean)
open Matrix OracleComp OracleSpec Quantum Finset
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 1024

abbrev Log (X : Type) := QueryLog (X →ₒ Digest)

variable {X : Type} [Fintype X] [DecidableEq X] (L : Log X)

def seen (D : Memory X) := ∀ p ∈ L, D p.1 = some p.2
def agrees (h : Hash X) := seen L (Database.ofFun h)

omit [Fintype X] [DecidableEq X] in
theorem actual (h : Hash X) : agrees L h ↔ ∀ p ∈ L, h p.1 = p.2 := by
  simp [agrees,seen,Database.ofFun]

theorem projector (v : Wave (Memory X)) :
    checkProjector Digest L *ᵥ v = cut (seen L) v := by
  funext i
  rw [mulVec,dotProduct,sum_eq_single i]
  · rw [checkProjector_apply]
    by_cases ok : seen L i
    · rw [ite_eq_left ⟨rfl,ok⟩,one_mul,cut,ite_eq_left ok]
    rw [ite_eq_right (fun h => ok h.2),zero_mul,cut,ite_eq_right ok]
  · intro d _ ne
    rw [checkProjector_apply,ite_eq_right (fun h => ne h.1.symm),zero_mul]
  simp

def gate : Matrix (Hash X) (Hash X) ℂ := diagonal (fun h => if agrees L h then 1 else 0)

theorem intertwine : compressedCheckProjector L * embed X = embed X * gate L := by
  let E := basisMatrix (Database.ofFun : Hash X → Memory X)
  have eq : checkProjector Digest L * E = E * gate L := by
    ext d h
    rw [checkProjector,gate,diagonal_mul,mul_diagonal]
    by_cases hd : d = Database.ofFun h
    · subst d
      simp [E,basisMatrix_apply,agrees,seen]
    simp [E,basisMatrix_apply,hd]
  change (compressAll X Digest * checkProjector Digest L * compressAll X Digest) *
    (compressAll X Digest * E) = compressAll X Digest * E * gate L
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (compressAll X Digest) (compressAll X Digest),
    compressAll_mul_self,Matrix.one_mul,Matrix.mul_assoc,eq,Matrix.mul_assoc]

theorem true_mass (v : Wave (Hash X)) :
    (mean fun h => if agrees L h then ‖v h‖ ^ 2 else 0) =
      mass (compressedCheckProjector L *ᵥ (embed X *ᵥ (fun h => factor X * v h))) := by
  rw [mulVec_mulVec,intertwine,← mulVec_mulVec]
  have eq : gate L *ᵥ (fun h => factor X * v h) =
      fun h => factor X * cut (agrees L) v h := by
    funext h
    by_cases hL : agrees L h <;>
      simp [gate,mulVec,dotProduct,Matrix.diagonal_apply,cut,ite_mul,hL]
  rw [eq,HayatePurification.total]
  congr 1
  funext h
  by_cases hL : agrees L h <;> simp [cut,hL]

def tolerance : ℝ := 1/2^223
def overhead : ℝ := 1/2^221

theorem tolerable (cap : (loggedCells L).card ≤ 2^65) :
    ‖compressedCheckProjector L - checkProjector Digest L‖ ≤ tolerance := by
  apply le_of_sq_le_sq _ (by unfold tolerance; positivity)
  refine (l2_opNorm_compressedCheckProjector_sub_sq_le L).trans ?_
  rw [HayateDatabase.Probe.cardinality,Nat.cast_pow,Nat.cast_ofNat]
  have h : ((loggedCells L).card : ℝ) ≤ 2^65 := by exact_mod_cast cap
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : (0:ℝ) ≤ 2^512)).trans ?_
  unfold tolerance
  norm_num

theorem estimate (a b : ℝ) (ha : 0 ≤ a) (hle : a ≤ b) :
    (a + tolerance * b)^2 ≤ a^2 + overhead * b^2 := by
  have h : 2*tolerance+tolerance^2 ≤ overhead := by unfold tolerance overhead; norm_num
  have hb := ha.trans hle
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hb)
    (by unfold tolerance; positivity : (0:ℝ) ≤ 2*tolerance)
  linarith

theorem compared (cap : (loggedCells L).card ≤ 2^65) (v : Wave (Memory X)) :
    mass (compressedCheckProjector L *ᵥ v) ≤ mass (cut (seen L) v) + overhead * mass v := by
  have h := HayateWave.op (compressedCheckProjector L - checkProjector Digest L) v
  have le := h.trans (mul_le_mul_of_nonneg_right (tolerable L cap) (HayateWave.pos v))
  rw [sub_mulVec,projector] at le
  have tri := HayateWave.triangle (cut (seen L) v)
    (compressedCheckProjector L *ᵥ v - cut (seen L) v)
  rw [add_sub_cancel] at tri
  have h₁ := tri.trans (add_le_add le_rfl le)
  rw [← HayateWave.square,← HayateWave.square,← HayateWave.square]
  exact (pow_le_pow_left₀ (HayateWave.pos _) h₁ 2).trans
    (estimate _ _ (HayateWave.pos _) (HayateWave.projection _ _))

end
end FormalProof4FHE.HasteBoots.HayateConsistency
