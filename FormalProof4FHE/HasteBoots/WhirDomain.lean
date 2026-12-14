module
public import FormalProof4FHE.HasteBoots.WhirOrdinary
public import FormalProof4FHE.HasteBoots.NativeNTTRoots
public import FormalProof4FHE.HasteBoots.ConcreteNTTBitReverse

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDomain
open NativeFields NativeNTTRoots ConcreteNTTBitReverse
open WhirGoldFour (K)
open WhirOrdinary WhirClassicalRounds WhirAgreement WhirLine
noncomputable section

/-- The repeated squarings in domain_generator. -/
def shrink (w : Goldilocks) : ℕ → Goldilocks
  | 0 => w
  | s+1 => (shrink w s)^2

theorem shrink_eq (w : Goldilocks) (s : ℕ) : shrink w s = w^(2^s) := by
  induction s with
  | zero => simp [shrink]
  | succ s ih => rw [shrink,ih,pow_succ (2 : ℕ) s,pow_mul]

def points (b : ℕ) (w : Goldilocks) (s : ℕ) (i : Fin (2^b)) : K :=
  algebraMap Goldilocks K ((shrink w s) ^ word b i.val)

theorem distinct {b s : ℕ} {w : Goldilocks} (width : b ≤ 64)
    (root : IsPrimitiveRoot w (2^(b+s))) : Function.Injective (points b w s) := by
  have h : IsPrimitiveRoot (shrink w s) (2^b) := by
    rw [shrink_eq]
    exact root.pow (by positivity) (by rw [← Nat.pow_add, Nat.add_comm s])
  intro i j e
  apply Fin.ext
  exact word_injective b _ _ width i.isLt j.isLt
    (h.pow_inj (word_lt b _ width) (word_lt b _ width) ((algebraMap Goldilocks K).injective e))

theorem checked {b s : ℕ} {w : Goldilocks} (width : b ≤ 64) (pos : 0 < b+s)
    (half : w^(2^(b+s-1)) = -1) : Function.Injective (points b w s) := by
  apply distinct width
  have h := NTTRootCheck.primitive_of_half_power _ w goldilocks_odd half
  rwa [Nat.sub_add_cancel pos] at h

def domain (b : ℕ) := points b goldilocksTop (32-b)

theorem domain_injective {b : ℕ} (bound : b ≤ 32) : Function.Injective (domain b) := by
  apply distinct (by omega)
  rw [Nat.add_sub_of_le bound]
  exact goldilocksTop_primitive

theorem line {b k : ℕ} {agr : ℚ} (bound : b ≤ 32)
    (c : Certificate (2^b) k agr) (ok : Checked c) :
    Line (code (domain b) (k-1) c.A) ((2^b)^2*2^32-1) :=
  gold_line c _ (domain_injective bound) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2

open WhirParameters LiftWhirAndGkr

def Scheduled {s : WhirSchedule} {tail i : ℕ} (c : Round s tail i) :=
  let b := s.roundDomainBits i
  let k := 2 ^ s.roundVars i + if i = 0 then tail else 0
  Line (code (domain b) (k-1) c.A) ((2^b)^2*2^32-1) ∧
    ∀ (w : Goldilocks) (shift : ℕ), 0 < b+shift → w^(2^(b+shift-1)) = -1 →
      Line (code (points b w shift) (k-1) c.A) ((2^b)^2*2^32-1)

theorem of_checked {s : WhirSchedule} {tail i : ℕ} (bound : s.roundDomainBits i ≤ 32)
    (c : Round s tail i) (ok : Checked c) : Scheduled c := by
  refine ⟨line bound c ok, ?_⟩
  intro w shift pos half
  exact gold_line c _ (checked (by omega) pos half) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2

theorem scheduled :
    (∀ i, Scheduled (main13 i)) ∧ (∀ i, Scheduled (main14 i)) ∧
    (∀ i, Scheduled (key13 i)) ∧ (∀ i, Scheduled (key14 i)) ∧
    (∀ i, Scheduled (aux14 i)) := by
  obtain ⟨a,b,c,d,e⟩ := all_checked
  refine ⟨fun i => of_checked ?_ _ (a i),fun i => of_checked ?_ _ (b i),fun i => of_checked ?_ _ (c i),
    fun i => of_checked ?_ _ (d i),fun i => of_checked ?_ _ (e i)⟩
  all_goals fin_cases i <;> decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirDomain
