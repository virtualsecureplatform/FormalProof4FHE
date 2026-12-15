module
public import FormalProof4FHE.HasteBoots.WhirBetaCandidates

@[expose] public section
/-! Charge only pairs admitting a common set of agreement positions.
The separating scalar is internal to the counting proof. -/
namespace FormalProof4FHE.HasteBoots.WhirJointPairs
noncomputable section
open WhirGoldFour (K)
open WhirAgreement (Graph)
open WhirIncidence (atZ clashes clashes_card)
open WhirBetaCandidates (Table)
open WhirEtaCounting (initial)
open WhirCandidateLedger (Candidate)
open WhirEtaBase (Extraction)
open NativeFields (Goldilocks)
open Polynomial Finset
open scoped Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable (j : Fin 4)

def close (t : Table) (r : Graph K) :=
  r.1.natDegree < 2^15 ∧ r.2.natDegree < 2^15 ∧
    ∃ s : Finset (Fin (2^17)), initial.A ≤ s.card ∧
      ∀ i ∈ s, r.1.eval (t.xs i) = t.words 0 i ∧ r.2.eval (t.xs i) = t.words j i

theorem project (t : Table) (r : Graph K) (h : close j t r) (z : K) :
    WhirCounting.Close (2^15) initial.A t.xs (t.words 0 + z • t.words j) (atZ r z) := by
  obtain ⟨a,b,s,sz,ok⟩ := h
  refine ⟨lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt a ((natDegree_C_mul_le _ _).trans_lt b)),s,sz,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := ok i hi
  simp only [atZ,eval_add,eval_mul,eval_C,ha,hb,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem separate {F : Type} [Field F] [Fintype F] (u : Finset (Graph F))
    (small : u.card^2 < Fintype.card F) :
    ∃ z : F, Set.InjOn (fun r => atZ r z) u := by
  have sz : ((u ×ˢ u).biUnion clashes).card < Fintype.card F := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum (fun i _ => clashes_card i))) ?_
    rw [sum_const,smul_eq_mul,mul_one,card_product,← sq]
    exact small
  have ex : ∃ z, z ∉ (u ×ˢ u).biUnion clashes := by
    by_contra! all
    rw [eq_univ_of_forall all,card_univ] at sz
    exact Nat.lt_irrefl _ sz
  obtain ⟨z,hz⟩ := ex
  have inj : Set.InjOn (fun r => atZ r z) u := by
    intro r hr v hv eq
    by_contra diff
    apply hz
    rw [mem_biUnion]
    refine ⟨(r,v),mem_product.mpr ⟨hr,hv⟩,?_⟩
    rw [clashes,mem_filter]
    exact ⟨mem_univ z,diff,eq⟩
  exact ⟨z,inj⟩

theorem bound (t : Table) (s : Finset (Graph K)) (ok : ∀ r ∈ s, close j t r) :
    s.card ≤ 2^33 := by
  by_contra! h
  obtain ⟨u,sub,len⟩ := exists_subset_card_eq h
  have small : u.card^2 < Fintype.card K := by
    rw [len,WhirGoldFour.card]
    exact lt_of_lt_of_le (by decide +kernel) WhirParameters.goldExt4Size_ge_pow255
  obtain ⟨z,inj⟩ := separate u small
  have cap : (u.image (fun r => atZ r z)).card ≤ 2^33 := by
    apply WhirTaylor.gold_list (α := 17) (β := 0) (k := 2^15)
      (agr := LiftWhirAndGkr.round7AgreementUpper 2) (by exact initial) (by decide +kernel)
      (by unfold WhirTaylor.small; decide +kernel) t.xs (t.words 0 + z • t.words j) t.distinct
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact project j t r (ok r (sub hr)) z
  rw [card_image_of_injOn inj,len] at cap
  omega

theorem finite (t : Table) : {r | close j t r}.Finite := by
  by_contra inf
  obtain ⟨s,sub,len⟩ := Set.Infinite.exists_subset_card_eq inf (2^33+1)
  have := bound j t s (fun _ h => sub h)
  omega

def pairs (t : Table) := (finite j t).toFinset

theorem size (t : Table) : (pairs j t).card ≤ 2^33 :=
  bound j t _ fun _ h => (finite j t).mem_toFinset.mp h

def decode (p : Candidate) : WhirOtp.Memory :=
  fun l => Function.invFun (algebraMap Goldilocks K) (WhirBooleanRows.decode 15 p.coeff l)

theorem covers {t : Table} {f : WhirEtaTransfer.Frame} (e : Extraction f)
    (domain : t.xs = f.xs) (aux : t.words 0 = f.words (0 : Fin 4).castSucc)
    (row : t.words j = f.words j.castSucc) :
    ∃ r ∈ pairs j t, decode r.1 = e.base 0 ∧ decode r.2 = e.base j := by
  have mem (u : Fin 4) : decode (e.polys u.castSucc) = e.base u := by
    funext l
    rw [decode,← e.rows]
    exact Function.leftInverse_invFun (algebraMap Goldilocks K).injective _
  refine ⟨(e.polys (0 : Fin 4).castSucc,e.polys j.castSucc),
    ?_,mem 0,mem j⟩
  apply (finite j t).mem_toFinset.mpr
  refine ⟨e.deg _,e.deg _,_,e.many,?_⟩
  intro l hl
  rw [domain,aux,row]
  exact ⟨(mem_filter.mp hl).2 _,(mem_filter.mp hl).2 _⟩

end
end FormalProof4FHE.HasteBoots.WhirJointPairs
