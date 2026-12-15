module
public import FormalProof4FHE.HasteBoots.WhirHonestFinal

@[expose] public section
/-! Construct the last codeword and the 64 transmitted coefficients
from a common input row. The root is independent of alpha and the nonce. -/
namespace FormalProof4FHE.HasteBoots.WhirFinalCode
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirProofRounds (Final commit target finish)
open WhirHonestFinal (Agrees generate root verified)
open WhirHonestDraw (Valid)
open WhirJointQueries (Nonce)
open WhirMultiProof (Quartic extValue)
open WhirCosetEvaluation (domain value addr exact_fold pow_eval)
open WhirSharedSumcheck (folds dot)
open WhirClaimWords (encode decoded)
noncomputable section

variable (omega : K) (a : ℕ → K) (alpha : Fin 1 → K) (nonce : Nonce)

def table (i : ℕ) (j : Fin (2^1)) : Quartic :=
  if h : i < 2^13 then
    encode (value (6+1) a (domain omega (13+1) (addr (b := 13) ⟨i,h⟩ j))) (fun _ => false)
  else 0

def message : Final where
  poly i := encode (folds (List.ofFn alpha) a i.val) (fun _ => false)
  nonce := nonce
  opening := ⟨[],[]⟩

theorem cell (i : Fin (2^13)) (j : Fin (2^1)) :
    extValue (table omega a i.val j) =
      value (6+1) a (domain omega (13+1) (addr i j)) := by
  rw [table,dite_eq_left i.isLt,decoded]

theorem coefficient (i : ℕ) (hi : i < 64) :
    target (message a alpha nonce) i = folds (List.ofFn alpha) a i := by
  rw [target,dite_eq_left hi]
  exact decoded _ _

theorem agreement (half : omega^(2^(13+1-1)) = -1) (i : Fin (2^13)) :
    Agrees (message a alpha nonce) (table omega a) omega alpha i := by
  unfold Agrees
  simp only [cell,pow_eval]
  rw [exact_fold WhirGoldFour.two (by decide) half i 6 a alpha]
  unfold value dot
  apply Finset.sum_congr rfl
  intro j hj
  rw [coefficient a alpha nonce j (Finset.mem_range.mp hj)]

variable (w : World) (tr : Transcript) (ctx : Digest) (g : ℕ) (weight : ℕ → K) (sigma : K)

def proof := generate w tr (message a alpha nonce) ctx (table omega a)

theorem accepted (half : omega^(2^(13+1-1)) = -1) :
    answer (finish tr (proof omega a alpha nonce w tr ctx) ctx
      (root w ctx (table omega a)) g omega alpha weight sigma) w = some () ↔
    Valid w (commit (message a alpha nonce) tr) nonce g ∧
      dot 64 (folds (List.ofFn alpha) a) weight = sigma := by
  rw [proof,verified]
  have eq : (∑ i ∈ Finset.range 64, target (message a alpha nonce) i * weight i) =
      dot 64 (folds (List.ofFn alpha) a) weight := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [coefficient a alpha nonce i (Finset.mem_range.mp hi)]
  rw [eq]
  exact and_congr Iff.rfl ⟨fun h => h.2,fun h =>
    ⟨fun i _ => agreement omega a alpha nonce half i,h⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirFinalCode
