module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLast

@[expose] public section
/-! Build the final message and prove its sampled evaluations agree with the folded row. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePolynomial
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirMainOpenings (Final commit target finish)
open WhirHonestCompleteLast (Agrees generate root verified)
open WhirHonestDraw (Valid)
open WhirJointQueries (Nonce)
open WhirMultiProof (Quartic extValue)
open WhirCosetEvaluation (domain value addr exact_fold pow_eval)
open WhirSharedSumcheck (folds dot)
open WhirClaimWords (encode decoded)
noncomputable section

variable (omega : K) (a : ℕ → K) (alpha : Fin 3 → K) (nonce : Nonce)

def table (i : ℕ) (j : Fin (2^3)) : Quartic :=
  if h : i < 2^12 then
    encode (value (6+3) a (domain omega (12+3) (addr (b := 12) ⟨i,h⟩ j))) (fun _ => false)
  else 0

def message : Final where
  poly i := encode (folds (List.ofFn alpha) a i.val) (fun _ => false)
  nonce := nonce
  opening := ⟨[],[]⟩

theorem cell (i : Fin (2^12)) (j : Fin (2^3)) :
    extValue (table omega a i.val j) =
      value (6+3) a (domain omega (12+3) (addr i j)) := by
  rw [table,dite_eq_left i.isLt,decoded]

theorem coefficient (i : ℕ) (hi : i < 64) :
    target (message a alpha nonce) i = folds (List.ofFn alpha) a i := by
  rw [target,dite_eq_left hi]
  exact decoded _ _

theorem agreement (half : omega^(2^(12+3-1)) = -1) (i : Fin (2^12)) :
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

theorem accepted (half : omega^(2^(12+3-1)) = -1) :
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
end FormalProof4FHE.HasteBoots.WhirHonestCompletePolynomial
