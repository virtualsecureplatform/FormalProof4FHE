module
import all FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalProgram

namespace FormalProof4FHE.HasteBoots.ClassicalAudit
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine (Machine)
open WhirConcreteV13ClassicalDomain (frame)
open WhirConcreteV13ClassicalRandom (Family failure ideal)
open WhirConcreteV13ClassicalAdvice (twoPhase)
open WhirConcreteV13ClassicalHybrid (Seed plug violation SamplerBound HashBound)
open WhirConcreteV13ClassicalCost (work)

inductive State where
  | start
  | query (a : Input)
  | key (a b : Input)
  | ready (t : Trusted) (a b : Input)
  | registered (r : Reply)
  | finish (r : Reply)

def attack (aux : Input) (pair : Trusted → Input → Input → Pair)
    (proof : Reply → Request) : Machine 2 State
  | .start => .read (frame (n := 2) (by decide) ⟨1,0,true,aux⟩) 7 23 State.query
  | .query a => .read (a ++ aux) 0 64 (State.key a)
  | .key a b => .publicKey (fun t => .ready t a b)
  | .ready t a b => .register 1 (pair t a b) State.registered
  | .registered r => .submit 1 (proof r) State.finish
  | .finish _ => .halt

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Family 2 Ω State)

example (key : Ω → WhirConcreteV13Key.Coins) (pads : Ω → Fin 2 → Pads)
    (aux : Ω → Input) (pair : Trusted → Input → Input → Pair) (proof : Reply → Request) :
    ideal μ 2 (failure (by decide) (⟨key,pads,fun r => attack (aux r) pair proof,
      fun _ => .start⟩ : Family 2 Ω State) (2^48)) ≤ 1 / 2^80 :=
  WhirConcreteV13ClassicalRandom.lifetime _ _ μ

example (P Q : ℕ) :
    ideal μ 2 (twoPhase (by decide) F P Q) ≤ ((P+Q : ℕ) : ENNReal) / 2^128 :=
  WhirConcreteV13ClassicalAdvice.preprocessing _ F μ P Q

example (G : Fin 2 → Family 2 Ω State) (select : Ω × Raw 2 → Fin 2) (W : ℕ) :
    ideal μ 2 {x | x ∈ failure (by decide) (G (select x)) W} ≤
      (2 : ENNReal) * ((W : ENNReal) / 2^128) := by
  have h := WhirConcreteV13ClassicalAdvice.leakage (by decide) μ G select W
  rw [Nat.cast_ofNat] at h
  exact h

example (ν : Measure (Seed Ω 2)) (H : World)
    (δH δR : ENNReal) (T W : ℕ)
    (budget : ∀ x, work (WhirConcreteV13ClassicalRandom.output (by decide) F (plug H x) T).trace ≤ W)
    (hash : HashBound (by decide) F μ H T W δH)
    (rng : SamplerBound (by decide) F μ ν H T δR) :
    ν (violation (by decide) F H T) ≤ (W : ENNReal) / 2^128 + δH + δR :=
  WhirConcreteV13ClassicalHybrid.endToEnd _ F μ ν H T W δH δR budget hash rng

open WhirConcreteV13ClassicalProgram (compileProgram OpCode Ports)

def loop : Fin 2 → OpCode 2 1 0 0 :=
  fun i => if i = 0 then .submit 1 else .branch 0 1 0

example (io : Ports 2 1) (t : Trusted) (pads : Fin 2 → Pads) (z : Realization 2)
    (u : World) (T A : ℕ) (d : Registry 2) :
    WhirConcreteV13ClassicalCost.total WhirConcreteV13ClassicalCost.attempts
      (WhirConcreteV13ClassicalMachine.run t pads z u
        (compileProgram io loop Fin.elim0 Fin.elim0) T
        ⟨0,fun _ => false,fun _ => false,A⟩ d).trace ≤ A :=
  WhirConcreteV13ClassicalProgram.quota io loop _ _ t pads z u T
    ⟨0,fun _ => false,fun _ => false,A⟩ d

end
end FormalProof4FHE.HasteBoots.ClassicalAudit
