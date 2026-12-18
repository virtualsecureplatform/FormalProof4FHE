module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalHybrid

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalProgram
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

open WhirConcreteV13ClassicalMachine (Machine run record stop)
open WhirConcreteV13ClassicalCost (total attempts)
open WhirConcreteV13ClassicalRandom (Family output ideal)
open WhirConcreteV13ClassicalHybrid (Seed plug violation HashBound SamplerBound)
open WhirHonestStreamPrice (cap)
open WhirConcreteV13Key (Coins)

abbrev Bits (b : ℕ) := Fin b → Bool

/-- Fixed typed I/O conventions, shared by programs. Each call exchanges
a buffer with the service. Local instructions have no access to codecs. -/
structure Ports (n b : ℕ) where
  query : Bits b → Input × ℕ × ℕ
  pair : Bits b → Fin n × Pair
  proof : Bits b → Fin n × Request
  key : Trusted → Bits b
  bytes : Input → Bits b
  reply : Reply → Bits b

/-- A finite stored program. A private step operates on individual bits.
The two banks let the program retain memory across service calls. -/
inductive OpCode (k b a r : ℕ) where
  | halt
  | nand (x y dst : Fin b) (pc : Fin k)
  | branch (x : Fin b) (yes no : Fin k)
  | advice (i : Fin a) (dst : Fin b) (pc : Fin k)
  | randomBit (i : Fin r) (dst : Fin b) (pc : Fin k)
  | load (i dst : Fin b) (pc : Fin k)
  | store (i dst : Fin b) (pc : Fin k)
  | publicKey (pc : Fin k)
  | read (pc : Fin k)
  | register (pc : Fin k)
  | submit (pc : Fin k)

structure State (k b : ℕ) where
  pc : Fin k
  mem : Bits b
  buf : Bits b
  remaining : ℕ

variable {n k b a r : ℕ} (io : Ports n b)
    (code : Fin k → OpCode k b a r) (aux : Bits a) (tape : Bits r)

def compileProgram : Machine n (State k b) := fun s =>
  let put := fun i x pc => {s with pc, mem := Function.update s.mem i x}
  let recv := fun pc buf => {s with pc, buf}
  match code s.pc with
  | .halt => .halt
  | .nand x y dst pc => .localStep (put dst (!(s.mem x && s.mem y)) pc)
  | .branch x yes no => .localStep {s with pc := if s.mem x then yes else no}
  | .advice i dst pc => .localStep (put dst (aux i) pc)
  | .randomBit i dst pc => .localStep (put dst (tape i) pc)
  | .load i dst pc => .localStep (put dst (s.buf i) pc)
  | .store i dst pc => .localStep (recv pc (Function.update s.buf dst (s.mem i)))
  | .publicKey pc => .publicKey fun t => recv pc (io.key t)
  | .read pc =>
    let q := io.query s.buf
    .read q.1 q.2.1 q.2.2 fun x => recv pc (io.bytes x)
  | .register pc =>
    let p := io.pair s.buf
    .register p.1 p.2 fun x => recv pc (io.reply x)
  | .submit pc =>
    if s.remaining = 0 then .halt else
    let p := io.proof s.buf
    .submit p.1 p.2 fun x => {recv pc (io.reply x) with remaining := s.remaining - 1}

theorem quota (t : Trusted) (pads : Fin n → Pads) (z : Realization n)
    (u : World) (T : ℕ) (s : State k b) (d : Registry n) :
    total attempts (run t pads z u (compileProgram io code aux tape) T s d).trace ≤
      s.remaining := by
  induction T generalizing s d with
  | zero => simp [run,stop,total]
  | succ T ih =>
    rw [run]
    conv => lhs; arg 2; arg 1; unfold compileProgram
    cases code s.pc <;> simp only [record,stop,total,List.map_cons,List.sum_cons,
      attempts,Nat.zero_add,List.map_nil,List.sum_nil]
    · exact Nat.zero_le _
    all_goals try exact ih _ _
    by_cases e : s.remaining = 0
    · simp [e]
    · simp only [e,↓reduceIte,List.map_cons,List.sum_cons,attempts]
      rw [Nat.add_comm]
      exact (Nat.add_le_add_right (ih _ _) 1).trans (show s.remaining - 1 + 1 ≤ s.remaining by omega)

variable {Ω : Type} (pc : Fin k) (A : ℕ) (draw : Ω → Bits r)
    (key : Ω → Coins) (pads : Ω → Fin n → Pads)

def family : Family n Ω (State k b) where
  key := key
  pads := pads
  code x := compileProgram io code aux (draw x)
  initial _ := ⟨pc,fun _ => false,fun _ => false,A⟩

variable (fit : n ≤ 2^64) [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

local notation "F" => family io code aux pc A draw key pads

theorem metered (P Q : ℕ) :
    ideal μ n {x | (output fit F x (P+Q)).bad} ≤
      ((2*(P+Q) + cap*A : ℕ) : ENNReal) / 2^128 := by
  refine WhirConcreteV13ClassicalRandom.limited fit F μ (P+Q) A ?_
  intro x
  exact quota io code aux (draw x.1)
    (WhirConcreteV13ClassicalVisible.key (key x.1) x.2.2)
    (pads x.1) (session fit x.2) x.2.2 (P+Q) ((F).initial x.1) (fun _ => none)

theorem concrete (ν : Measure (Seed Ω n)) (H : World) (P Q : ℕ) (δH δR : ENNReal)
    (hash : HashBound fit F μ H (P+Q) (2*(P+Q) + cap*A) δH)
    (rng : SamplerBound fit F μ ν H (P+Q) δR) :
    ν (violation fit F H (P+Q)) ≤
      ((2*(P+Q) + cap*A : ℕ) : ENNReal) / 2^128 + δH + δR := by
  refine WhirConcreteV13ClassicalHybrid.bounded fit F μ ν H (P+Q) A δH δR ?_ hash rng
  intro x
  exact quota io code aux (draw x.1)
    (WhirConcreteV13ClassicalVisible.key (key x.1) H)
    (pads x.1) (session fit (plug H x).2) H (P+Q) ((F).initial x.1) (fun _ => none)

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalProgram
