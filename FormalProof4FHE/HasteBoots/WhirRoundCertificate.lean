module
public import FormalProof4FHE.HasteBoots.WhirRoundBinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundCertificate
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirRoundExposure (Pick pick indices rare charge)
open WhirRoundBinding (Claim pool pool_bound stable checked word data)
open WhirRoundFold (bits lanesLog queries degreeLog errors passing correct)
open WhirSharedMachine (history seen first)
open WhirStoppedCache (before frozenCache unseen)
open WhirMerkleCache (cache cut cut_le)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
  (q : ℕ) (out : Pick S A Input)

/-- All exposed inputs plus one possibly unopened request at return. -/
def eligible (x : Input) (w : World) :=
  seen step x q start w = true ∨ x = pick step start q out w

def nominate (j : Fin (q+1)) : Pick S A Input :=
  if j.val = q then out else fun h _ => (first step h).getD []

theorem locate (x : Input) (w : World) (hx : eligible step start q out x w) :
    ∃ j : Fin (q+1), pick step start j (nominate step q out j) w = x ∧
      seen step x j start w = false ∧ cache step start j w = frozenCache step start q x w := by
  let stop := fun (_ : ℕ) h => first step h = some x
  let j : Fin (q+1) := ⟨before step start q x w,Nat.lt_succ_of_le (cut_le step start stop q w)⟩
  refine ⟨j,?_,unseen step start q x w,rfl⟩
  by_cases last : j.val = q
  · rcases hx with yes | eq
    · have h := unseen step start q x w
      rw [show before step start q x w = q from last,yes] at h
      contradiction
    rw [nominate,ite_eq_left last,last]
    exact eq.symm
  have spec (test : ℕ → ((S ⊕ A) × List Observation) → Prop) :
      let k := cut step start test q w
      k = q ∨ test k (history step k start w) :=
    Nat.find_spec (WhirMerkleCache.exists_cut step start test q w)
  have firstEq : first step (history step j start w) = some x :=
    (spec stop).resolve_left last
  rw [nominate,ite_eq_right last,pick,firstEq]
  rfl

variable (i : Fin 4) (reader : Input → Cache → Claim i) (e : ℕ)

def certified (a : Claim i) (old final : Cache) (js : List ℕ) :=
  word a.source old = word a.source final ∧
    (checked a final js →
      (∀ j ∈ js, j ∈ (passing i (data a final)).image Fin.val) ∧
      e + (2^degreeLog i - 1) < (passing i (data a final)).card ∧
      ∀ src, (errors i (data a final) src).card ≤ e → correct i (data a final) src)

def validAt (t : ℕ) (w : World) := ∀ x, eligible step start q out x w →
  let old := frozenCache step start q x w
  certified i e (reader x old) old (cache step start q w) (indices (bits i) t x w)

def valid := validAt step start q out i reader e (queries i)

variable (j : Fin (q+1))

def protect : Pick S A (Finset NativeRootMessage.Digest) := fun h c =>
  pool (reader (nominate step q out j h c) c).source c

def breach := {w | ¬ stable
  (reader (pick step start j (nominate step q out j) w) (cache step start j w)).source
  (cache step start j w) (cache step start q w)}

def cost (n : ℕ) := (n : ENNReal) * ((max n (5 * 2^16) : ℕ) / (2 : ENNReal)^512)

theorem guard :
    law (breach step start q out i reader j) ≤ cost q := by
  refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start j
    (protect step q out i reader j) q (5 * 2^16) (Nat.le_of_lt_succ j.isLt)
    (fun _ => pool_bound _ _)).trans ?_)
  · intro w h
    by_contra ok
    exact h ⟨fun c => ok (.inl c),fun c => ok (.inr c)⟩
  exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right
    (Nat.cast_le.mpr (max_le_max (Nat.le_of_lt_succ j.isLt) le_rfl)) _) bot_le

def good : Pick S A (Finset (Fin (2^bits i))) := fun h c =>
  passing i (data (reader (nominate step q out j h c) c) c)

variable (t : ℕ) (r : ENNReal)

def unlikelyAt := rare step start j (bits i) t (nominate step q out j)
  (good step q out i reader j) (r)

theorem coverAt
    (size : (((e + (2^degreeLog i - 1) : ℕ) : ENNReal) / 2^bits i)^t ≤ r) :
    {w | ¬ validAt step start q out i reader e t w} ⊆ ⋃ k : Fin (q+1),
      breach step start q out i reader k ∪ unlikelyAt step start q out i reader k t r := by
  intro w h
  by_contra avoid
  apply h
  intro x hx
  obtain ⟨k,hk,unused,eq⟩ := locate step start q out x w hx
  let old := frozenCache step start q x w
  let a := reader x old
  let final := cache step start q w
  let js := indices (bits i) t x w
  have ok : stable a.source old final := by
    by_contra no
    apply avoid
    refine Set.mem_iUnion.mpr ⟨k,.inl ?_⟩
    simp only [breach,Set.mem_ofPred_eq,hk,eq]
    exact no
  have le := WhirCacheAgreement.extends_final step start q x w
  have same := WhirRoundBinding.same a.source le ok
  have rewriteData : data a old = data a final := by rw [data,data,same]
  refine ⟨same,?_⟩
  intro checkedRows
  have pass := WhirRoundBinding.pass a le ok checkedRows
  have many : e + (2^degreeLog i - 1) < (passing i (data a old)).card := by
    by_contra! few
    apply avoid
    refine Set.mem_iUnion.mpr ⟨k,.inr ?_⟩
    have selected : pick step start k (good step q out i reader k) w =
        passing i (data a old) := by
      change passing i (data (reader (pick step start k (nominate step q out k) w)
        (cache step start k w)) (cache step start k w)) = _
      rw [hk,eq]
    simp only [unlikelyAt,rare,Set.mem_ofPred_eq,hk,selected]
    exact ⟨unused,(pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right
      (Nat.cast_le.mpr few) _) _).trans size,pass⟩
  rw [rewriteData] at many pass
  refine ⟨pass,many,?_⟩
  intro src near
  by_contra wrong
  exact many.not_ge (WhirRoundFold.card i (data a final) _ ⟨src,near,wrong⟩)

theorem boundAt
    (size : (((e + (2^degreeLog i - 1) : ℕ) : ENNReal) / 2^bits i)^t ≤ r) :
    law {w | ¬ validAt step start q out i reader e t w} ≤
      ((q+1 : ℕ) : ENNReal) * (cost q + r) := by
  refine (measure_mono (coverAt step start q out i reader e t r size)).trans
    ((measure_iUnion_fintype_le _ _).trans ?_)
  have width := (Nat.le_add_right (bits i) (lanesLog i)).trans
    (WhirRoundFold.dimensions i).2.1
  refine (Finset.sum_le_sum (g := fun _ => cost q + r) ?_).trans ?_
  · intro k _
    exact (measure_union_le _ _).trans (add_le_add (guard step start q out i reader k)
      (charge step start k _ _ _ _ width _))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

variable (n : ℕ)

def unlikely := rare step start j (bits i) (queries i) (nominate step q out j)
  (good step q out i reader j) (1 / 2^n)

theorem cover
    (size : (((e + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i ≤ 1 / 2^n) :
    {w | ¬ valid step start q out i reader e w} ⊆ ⋃ k : Fin (q+1),
      breach step start q out i reader k ∪ unlikely step start q out i reader k n :=
  coverAt step start q out i reader e (queries i) _ (WhirRoundCheck.cap _ _ _ _ size)

theorem bound
    (size : (((e + (2^degreeLog i - 1) : ℕ) : ℚ) / 2^bits i)^queries i ≤ 1 / 2^n) :
    law {w | ¬ valid step start q out i reader e w} ≤
      ((q+1 : ℕ) : ENNReal) * (cost q + 1 / 2^n) :=
  boundAt step start q out i reader e (queries i) _ (WhirRoundCheck.cap _ _ _ _ size)

end
end FormalProof4FHE.HasteBoots.WhirRoundCertificate
