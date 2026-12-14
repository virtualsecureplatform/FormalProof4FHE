module
public import FormalProof4FHE.HasteBoots.WhirMultiplicity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDeltaGroups
open WhirGoldFour (K)
open WhirOtp (Memory pad)
open WhirMultiplicity (Registration Balanced lhs rhs scale)
open WhirStageWeights (blind)
open WhirAuxLinear (combine trap count recover)
open WhirBetaCandidates (Table book)
open WhirLedgerCandidates (Pair memory sum_tests pair_card)
open WhirEtaBase (Extraction)
open Finset
open scoped Classical
noncomputable section

variable (r : Registration) (j : Fin 4) (aux mult : Memory)

/-- Collect every repetition assigned to the indicated table challenge. -/
def groupLhs (g : Fin r.count) :=
  ∑ i : Fin r.slots, if (r.sums i).group = g then
    (r.sums i).masked - pad aux (r.sums i).offset else 0

def constantTerm :=
  pad mult (blind j) + pad mult r.length - pad aux (r.off+r.length)

def errors : Fin (r.count+1) → K :=
  Fin.cons (constantTerm r j aux mult) (fun g => rhs r aux mult g - groupLhs r aux g)

def Separated :=
  constantTerm r j aux mult = 0 ∧ ∀ g, rhs r aux mult g = groupLhs r aux g

theorem regroup :
    (∑ g, scale r g * groupLhs r aux g) = lhs r aux := by
  simp only [groupLhs,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (r.sums i).group (mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro g _ ne
    rw [ite_eq_right (Ne.symm ne),mul_zero]

theorem vanishes (balanced : Balanced r j aux mult) :
    combine (errors r j aux mult) r.delta = 0 := by
  rw [errors,WhirAuxLinear.head]
  simp only [mul_sub,sum_sub_distrib]
  rw [← add_sub_assoc,sub_eq_zero]
  exact balanced.trans (regroup r aux).symm

theorem separate (balanced : Balanced r j aux mult)
    (clean : ¬ trap (errors r j aux mult) r.delta) : Separated r j aux mult := by
  have zero := recover _ _ clean (vanishes r j aux mult balanced)
  refine ⟨zero 0,fun g => ?_⟩
  have h := zero g.succ
  rw [errors,Fin.cons_succ] at h
  exact sub_eq_zero.mp h

/-- The challenge itself need not be reconstructed from its own prefix. -/
def atDelta (z : K) := {r with delta := z}

theorem change_delta (z : K) :
    errors (atDelta r z) j aux mult = errors r j aux mult := rfl

def bad (t : Table) := WhirLedgerCandidates.anyTest (fun i : Pair =>
  trap (errors r j (memory t 0 i.1) (memory t j i.2)))

theorem small (t : Table) : (univ.filter (bad r j t)).card ≤ 2^72 * r.count :=
  sum_tests _ _ _ (pair_card 36) (fun _ => count _)

variable {t : Table} {f : WhirEtaTransfer.Frame}

theorem covers (e : Extraction f) (domain : t.xs = f.xs)
    (words : t.words j = f.words j.castSucc) :
    ∃ i, memory t j i = e.base j := by
  have member : (book t j).accepts (e.polys j.castSucc) := by
    refine ⟨e.deg _,univ.filter (fun i => ∀ l, (e.polys l).eval (f.xs i) = f.words l i),e.many,?_⟩
    intro i hi
    rw [domain,words]
    exact (mem_filter.mp hi).2 j.castSucc
  obtain ⟨i,hi⟩ := (book t j).covers _ member
  refine ⟨i,?_⟩
  funext l
  rw [memory,hi,← e.rows]
  exact Function.leftInverse_invFun (algebraMap NativeFields.Goldilocks K).injective _

theorem extract (e : Extraction f) (domain : t.xs = f.xs)
    (auxEq : t.words 0 = f.words (0 : Fin 4).castSucc)
    (multEq : t.words j = f.words j.castSucc) (clean : ¬ bad r j t r.delta)
    (balanced : Balanced r j (e.base 0) (e.base j)) :
    Separated r j (e.base 0) (e.base j) := by
  apply separate _ _ _ _ balanced
  intro h
  obtain ⟨a,ha⟩ := covers 0 e domain auxEq
  obtain ⟨b,hb⟩ := covers j e domain multEq
  apply clean
  refine ⟨(a,b),?_⟩
  change trap (errors r j (memory t 0 a) (memory t j b)) r.delta
  rwa [ha,hb]

end
end FormalProof4FHE.HasteBoots.WhirDeltaGroups
