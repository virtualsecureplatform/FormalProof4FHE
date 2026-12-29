module
public import FormalProof4FHE.HasteBoots.HayateAdvice

@[expose] public section
/-!
# Arbitrary finite lengths for the prover's XOF queries

The requested length may be much greater than 4608. At each
query the prover controls a permutation with the entire answer.
The permutation may use any subset of the bytes. The cost is one
core query per call, independently of the length.
-/
namespace FormalProof4FHE.HasteBoots.HayateLong

open InputIndexedOracle (Byte Coordinate World law block shake)
open HayateByteDomain (D X bytes)
open HayateByteCalls (Verifier tapes)
open HayateClean (Work)
open HayateExtra (Other)
open HayateProfiles (Tape)
open HayateWave (Wave amp mass cut)
open HayateTwoOracles (Op)
open HayateMeasured (ordinary)
open MeasureTheory Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 23000

abbrev Address (n : ℕ) := D n ⊕ X n
abbrev Suffix (n k : ℕ) := Address n × Fin k

def extra (n k : ℕ) (i : Suffix n k) : Coordinate :=
  .inl (bytes n i.1,576*8+i.2.val)

theorem away (n k : ℕ) : Other (bytes n) (extra n k) := by
  intro u i eq
  have e : i.2.val = 576*8 + u.2.val := (Prod.mk.inj (Sum.inl.inj eq)).2
  omega

variable {n k : ℕ} {B S : Type}

def join (f : Suffix n k → Byte) (x : Address n) (t : Tape) (i : Fin k) : Byte :=
  if h : i.val < 576*8 then t ⟨i.val,h⟩ else f (x,⟨i.val - 576*8,by omega⟩)

theorem response (w : World) (x : Address n) :
    join (k := k) (w ∘ extra n k) x (tapes n w x) = block w (bytes n x) 0 k := by
  funext i
  rw [join]
  split
  · simp [tapes,HayateLaw.table,block]
  next h =>
    simp only [Function.comp_apply,extra,block,shake,Nat.zero_add]
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt h)]

structure Program (M H : Type) (k : ℕ) (B : Type)
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B] where
  init : Wave (Work M H B)
  small : amp init ≤ 1
  query : ℕ → M ⊕ H → (Fin k → Byte) → Equiv.Perm B
  step : ℕ → Op (Work M H B)

abbrev Circuit (n k : ℕ) (B : Type) [Fintype B] [DecidableEq B] :=
  Program (D n) (X n) k B

variable [Fintype B] [DecidableEq B] (p : Circuit n k B) (q : ℕ)

def short (f : Suffix n k → Byte) : HayateReversible.Circuit (D n) (X n) B where
  init := p.init
  small := p.small
  query j x t := p.query j x (join f x t)
  step := p.step

def Program.operator {M H : Type} [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (a : Program M H k B) (j : ℕ) := (a.step j).matrix

def run (w : World) : ℕ → Wave (Work (D n) (X n) B)
  | 0 => p.init
  | j+1 => p.operator j *ᵥ (fun z => run w j (z.1,
      (p.query j z.1 (block w (bytes n z.1) 0 k)).symm z.2))

theorem exact (w : World) :
    HayateReversible.run (short p (w ∘ extra n k)) (tapes n w) q = run p w q := by
  induction q with
  | zero => rfl
  | succ j ih =>
    rw [HayateReversible.run,run,ih]
    apply congrArg (p.operator j).mulVec
    funext z
    change run p w j (z.1,(p.query j z.1
      (join (w ∘ extra n k) z.1 (tapes n w z.1))).symm z.2) = _
    rw [response]

variable (v : Verifier n S) (steps : ℕ) (init : Work (D n) (X n) B → S) (bad : S → Prop)

def probability :=
  ∫ w : World, mass (cut (fun z => bad (HayateByteCalls.run v w (init z) steps)) (run p w q)) ∂law

theorem uniform : probability p q v steps init bad =
    ∫ w : World, ordinary v steps (short p (w ∘ extra n k)) q init bad ∂law := by
  rw [← HayateAdvice.uniform _ _ _ _ _ _ _ (away n k)]
  simp only [probability,HayateAdvice.probability,exact]

theorem bound {ε : ℝ}
    (ok : ∀ c : HayateReversible.Circuit (D n) (X n) B, ordinary v steps c q init bad ≤ ε) :
    probability p q v steps init bad ≤ ε := by
  have h := HayateAdvice.bound (extra n k) (short p) q v steps init bad (away n k)
    (fun _ => ok _)
  simp only [HayateAdvice.probability,exact] at h
  exact h

end
end FormalProof4FHE.HasteBoots.HayateLong
