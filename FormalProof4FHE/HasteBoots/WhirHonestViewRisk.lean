module
public import FormalProof4FHE.HasteBoots.WhirHonestViewRank

@[expose] public section
/-! Bound the primary failure using compatible configurations and actual guarded scan cost. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestViewRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost)
open WhirHonestAdaptiveClaims (completed sound)
open WhirHonestOuterRun (core)
open WhirHonestViewOptions (options essential)
open WhirHonestViewScan (view guarded exactView)
open WhirHonestViewRank (decode)
open WhirHonestWideOpening (price)
open WhirHonestWidePrice (limit)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k]
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (p : Program (Selection br ks index n m k))

def failure (w : World) :=
  let u := answer p w
  ∃ a, completed pow18 pr ctx b u w a ∧ ¬ sound u a

def fits (w : World) :=
  cost (view p) w + cost (core pow18 pr ctx b (answer p w)) w ≤ q

theorem bounded (M : ℕ) (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx b p w ∧ fits pow18 pr ctx q b p w ∧
      (options p w).card ≤ M} ≤ (M : ENNReal) * price pow18 q b n := by
  have bound := WhirHonestClaimBudget.family pow18 pr ctx q b
    (fun _ : Fin M => view p) (fun i => decode p i.val) (fun _ => guarded p) hq
  rw [Fintype.card_fin] at bound
  refine (measure_mono ?_).trans bound
  rintro w ⟨hit,short,small⟩
  obtain ⟨i,lt,eq⟩ := WhirHonestViewRank.index p w
  refine ⟨⟨i,lt.trans_le small⟩,?_⟩
  dsimp only
  rw [eq]
  exact ⟨short,hit⟩

theorem uniform (M : ℕ) (hq : q ≤ 2^128) (room : (essential p).card + b ≤ q)
    (width : ∀ w, (options p w).card ≤ M) :
    law {w | failure pow18 pr ctx b p w} ≤ (M : ENNReal) * price pow18 q b n := by
  refine (measure_mono ?_).trans (bounded pow18 pr ctx q b p M hq)
  intro w hit
  refine ⟨hit,?_,width w⟩
  obtain ⟨a,⟨r,o,done⟩,_⟩ := hit
  exact (Nat.add_le_add (exactView p w).2 ((WhirPrefixCongruence.done b _).mp done).1).trans room

theorem bits (d : ℕ) (hd : d ≤ 81) (hn : b * n ≤ 2^140)
    (room : (essential p).card + b ≤ limit) (width : ∀ w, (options p w).card ≤ 2^d) :
    law {w | failure pow18 pr ctx b p w} ≤ 1 / 2^(81-d) := by
  refine (uniform pow18 pr ctx limit b p _ WhirHonestWidePrice.range.2 room width).trans ?_
  refine (mul_le_mul' le_rfl ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 b n hn))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,Nat.add_sub_of_le hd,one_mul]

theorem automatic (hq : (essential p).card + b ≤ 2^128) :
    law {w | failure pow18 pr ctx b p w} ≤
      (WhirHonestViewRank.peak p : ENNReal) *
        price pow18 ((essential p).card + b) b n :=
  uniform pow18 pr ctx _ b p _ hq le_rfl (WhirHonestViewRank.below p)

theorem independent (hn : b * n ≤ 2^140) (room : (essential p).card + b ≤ limit)
    (same : ∀ w v, WhirHonestViewOptions.agree w v → answer p w = answer p v) :
    law {w | failure pow18 pr ctx b p w} ≤ 1 / 2^81 := by
  apply bits pow18 pr ctx b p 0 (by decide) hn room
  intro w
  rw [pow_zero]
  exact (WhirHonestViewRank.below p w).trans ((WhirHonestViewRank.single p).mpr same)

end
end FormalProof4FHE.HasteBoots.WhirHonestViewRisk
