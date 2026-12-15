module
public import FormalProof4FHE.HasteBoots.WhirHonestDraw

@[expose] public section
/-! Final polynomial verification using only the sampled blocks from
the full last table. The commitment fixes the polynomial before drawing. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFinal
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirProofRounds (Final commit draw target values authenticate finish compareAll compareAt accumulate)
open WhirHonestDraw (queries Valid accepted)
open WhirHonestPrepare (ensure_iff every)
open WhirMultiProof (Quartic ext extValue)
open WhirCosetFold (fold)
open WhirCosetEvaluation (domain powEval inverses)
open WhirHonestSiblings (Shape)
open WhirHonestQueries (opening lookup)
open scoped Classical
noncomputable section

variable (w : World) (tr : Transcript) (p : Final) (ctx : Digest)
    (data : ℕ → Fin (2^1) → Quartic) (g : ℕ) (omega : K) (alpha : Fin 1 → K)
    (weight : ℕ → K) (sigma : K)

def indices := (queries w (commit p tr) p.nonce 13 34).unique

def generate : Final where
  poly := p.poly
  nonce := p.nonce
  opening := opening w ctx 3 13 data (indices w tr p)

def Agrees (i : Fin (2^13)) :=
  fold (inverses omega 1 i) 1 (fun j => extValue (data i.val j)) alpha =
    powEval 6 (target p) (domain (omega^(2^1)) 13 i)

def root := WhirHonestTree.root w (fun i => ext ctx 3 i) data 13

theorem shape : Shape 13 (indices w tr p) :=
  WhirHonestQueries.positions (by decide : 13 ≤ 32) (by decide : 0 < 34)
    (challengeBytes w (WhirJointQueries.afterNonce
      (WhirJointQueries.seedPhase (commit p tr) w).run.1 p.nonce)
      (utf8 "WHIR coset queries v1") (34*8)).run.1.1

theorem read (i : ℕ) (hi : i ∈ indices w tr p) :
    values (generate w tr p ctx data).opening (indices w tr p) i = data i :=
  lookup data 0 (shape w tr p) hi

theorem comparisons :
    answer (WhirProofProgram.each
      (compareAll (generate w tr p ctx data) omega alpha (indices w tr p)) (indices w tr p)) w =
      some () ↔ ∀ i : Fin (2^13), i.val ∈ indices w tr p → Agrees p data omega alpha i := by
  rw [every]
  have test (j : ℕ) (hj : j ∈ indices w tr p) :
      answer (compareAll (generate w tr p ctx data) omega alpha (indices w tr p) j) w =
        some () ↔ Agrees p data omega alpha ⟨j,(shape w tr p).2.2.2 j hj⟩ := by
    have lt := (shape w tr p).2.2.2 j hj
    rw [compareAll,dite_eq_left lt,ensure_iff]
    have ret : answer (.pure (some ())) w = some () := rfl
    simp only [ret,and_true,compareAt,read w tr p ctx data j hj]
    rfl
  constructor
  · intro h i mem
    exact (test _ mem).mp (h _ mem)
  · intro h j mem
    exact (test _ mem).mpr (h _ mem)

theorem verified :
    answer (finish tr (generate w tr p ctx data) ctx (root w ctx data) g omega alpha weight sigma) w =
      some () ↔ Valid w (commit p tr) p.nonce g ∧
      (∀ i : Fin (2^13), i.val ∈ indices w tr p → Agrees p data omega alpha i) ∧
      (∑ i ∈ Finset.range 64, target p i * weight i) = sigma := by
  have eq : commit (generate w tr p ctx data) tr = commit p tr := rfl
  have nonce : (generate w tr p ctx data).nonce = p.nonce := rfl
  rw [finish,WhirHonestDraw.bind,eq,nonce,WhirHonestDraw.evaluate]
  split
  next good =>
    have auth : answer (authenticate ctx (root w ctx data) 3 13 (indices w tr p)
        (generate w tr p ctx data).opening) w = some () :=
      WhirHonestQueries.accepted w ctx 3 13 data _ (shape w tr p)
    rw [Option.bind_some,WhirHonestDraw.bind,← indices,auth,Option.bind_some,
      WhirHonestPrepare.success]
    have ret : answer (.pure (some ())) w = some () := rfl
    simp only [ensure_iff,ret,and_true,WhirProofRounds.accumulated,good,true_and]
    rw [← comparisons w tr p ctx data omega alpha]
    constructor
    · rintro ⟨⟨⟩,h,e⟩
      exact ⟨h,e⟩
    · rintro ⟨h,e⟩
      exact ⟨(),h,e⟩
  next bad => simp [bad]

end
end FormalProof4FHE.HasteBoots.WhirHonestFinal
