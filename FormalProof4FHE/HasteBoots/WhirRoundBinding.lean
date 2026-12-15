module
public import FormalProof4FHE.HasteBoots.WhirRoundExposure
public import FormalProof4FHE.HasteBoots.WhirOpeningRows

@[expose] public section
/-! The checked values are computed from submitted rows. The reference
word is decoded independently from the cache before the first exposure. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundBinding
open WhirGoldFour (K)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Collision Adds targets target_bound Quartic Verified ext extWord extValue)
open WhirCacheAgreement (Commitments Extends)
open WhirMerkleCache (protectedSet protected_card)
open WhirRoundFold (bits lanesLog degreeLog root Data passing)
open WhirCosetEvaluation (domain inverses powEval)
open WhirCosetFold (Block fold)
open scoped Classical
noncomputable section

inductive Source : Fin 4 → Type where
  | base (c : Commitments) (mask : Digest) (eta : K) : Source 0
  | extension (i : Fin 4) (ctx tree : Digest) : Source i

variable {i : Fin 4}

def pool : {i : Fin 4} → Source i → Cache → Finset Digest
  | _, .base c mask _, old =>
    targets old mask 15 ∪ Finset.univ.biUnion fun u => protectedSet c.ctx (c.roots u) 15 old
  | _, .extension j _ tree, old => targets old tree (bits j)

theorem pool_bound (s : Source i) (old : Cache) : (pool s old).card ≤ 5 * 2^16 := by
  cases s with
  | base c mask eta =>
    rw [pool]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (target_bound old mask 15)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
        protected_card c.ctx (c.roots u) 15 old))).trans ?_)
    simp
  | extension j ctx tree =>
    rw [pool]
    refine (target_bound old tree (bits i)).trans ?_
    fin_cases i <;> decide +kernel

def word : {i : Fin 4} → Source i → Cache → Fin (2^bits i) → Block K (lanesLog i)
  | _, .base c mask eta, old => WhirMultiProof.mixed (b := 15) (WhirBatchBridge.base c old)
      (WhirAuxMask.frozenMask old mask 0).proof c.ctx eta
  | _, .extension j ctx tree, old => extWord ctx j.val old tree (bits j) (lanesLog j)

def verified (final : Cache) (js : List ℕ) :
    {i : Fin 4} → Source i → (Fin (lanesLog i) → K) → (Fin (2^bits i) → K) → Prop
  | _, .base c mask eta, α, response =>
    ∃ b m d t, WhirOpeningRows.Accepted b m d t c final mask js ∧
      response = WhirOpeningRows.value (root 0) eta α b m
  | _, .extension j ctx tree, α, response =>
    ∃ (blocks : ℕ → Fin (2^lanesLog j) → Quartic) (aux : List Digest),
      Verified (fun k => ext ctx j.val k) blocks final tree (bits j) js aux ∧
      response = fun l => fold (inverses (root j) (lanesLog j) l) (lanesLog j)
        (fun k => extValue (blocks l.val k)) α

def stable (s : Source i) (old final : Cache) :=
  ¬ Collision old ∧ ¬ Adds old final (pool s old)

variable {old final : Cache} {js : List ℕ}


theorem base_safe {c : Commitments} {mask : Digest} {eta : K} (le : Extends old final)
    (safe : stable (.base c mask eta) old final) :
    WhirCacheAgreement.All c old final ∧ WhirMultiProof.Safe old final mask 15 := by
  have held : WhirCacheAgreement.All c old final := by
    refine ⟨le,fun u => ⟨safe.1,?_⟩⟩
    rintro ⟨x,v,hv,hf,ho⟩
    exact safe.2 ⟨x,v,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hv⟩),hf,ho⟩
  refine ⟨held,safe.1,?_⟩
  rintro ⟨x,v,hv,hf,ho⟩
  exact safe.2 ⟨x,v,Finset.mem_union_left _ hv,hf,ho⟩

theorem same (s : Source i) (le : Extends old final) (safe : stable s old final) :
    word s old = word s final := by
  cases s with
  | base c mask eta =>
    obtain ⟨held,hm⟩ := base_safe le safe
    rw [word,word]
    funext l j
    unfold WhirMultiProof.mixed
    apply congrArg (fun rows => WhirAuxLinear.combine rows eta)
    funext u
    refine Fin.lastCases ?_ (fun r => ?_) u
    · simp only [WhirMultiProof.rows,Fin.snoc_last,WhirAuxMask.frozenMask,
        WhirMultiProof.GroupProof.data,WhirCacheAgreement.word_same _ _ le hm _ l.isLt]
    · simp only [WhirMultiProof.rows,Fin.snoc_castSucc]
      exact WhirBatchBridge.base_same held r l j
  | extension _ ctx tree =>
    have hs : WhirMultiProof.Safe old final tree (bits i) := ⟨safe.1,safe.2⟩
    funext l j
    simp only [word,extWord,WhirCacheAgreement.word_same _ _ le hs _ l.isLt]

theorem binding (s : Source i) (le : Extends old final) (safe : stable s old final)
    (α : Fin (lanesLog i) → K) (response : Fin (2^bits i) → K)
    (ok : verified final js s α response) (l : Fin (2^bits i)) (hl : l.val ∈ js) :
    fold (inverses (root i) (lanesLog i) l) (lanesLog i) (word s old l) α = response l := by
  cases s with
  | base c mask eta =>
    rw [verified] at ok
    obtain ⟨b,m,d,t,h,rfl⟩ := ok
    obtain ⟨held,hm⟩ := base_safe le safe
    have opened := WhirAuxMask.opened hm
    exact WhirOpeningRows.mix_eq (root 0) eta α b m l 0 held opened h hl
  | extension _ ctx tree =>
    rw [verified] at ok
    obtain ⟨blocks,aux,h,rfl⟩ := ok
    rw [word,WhirMultiProof.ext_binding ⟨safe.1,safe.2⟩ h l hl]

structure Claim (i : Fin 4) where
  source : Source i
  challenge : Fin (lanesLog i) → K
  target : ℕ → K

def data (a : Claim i) (cache : Cache) : Data i :=
  ⟨word a.source cache,a.challenge,a.target⟩

def checked (a : Claim i) (cache : Cache) (indices : List ℕ) :=
  ∃ response, verified cache indices a.source a.challenge response ∧
    ∀ j ∈ indices, ∃ l : Fin (2^bits i), l.val = j ∧ response l =
      powEval (degreeLog i) a.target (domain (root i ^ (2^lanesLog i)) (bits i) l)

theorem pass (a : Claim i) (le : Extends old final) (safe : stable a.source old final)
    (ok : checked a final js) :
    ∀ j ∈ js, j ∈ (passing i (data a old)).image Fin.val := by
  obtain ⟨response,h,tests⟩ := ok
  intro j hj
  obtain ⟨l,rfl,eq⟩ := tests j hj
  rw [WhirCosetEvaluation.pow_eval] at eq
  exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(binding a.source le safe a.challenge response h l hj).trans eq⟩,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirRoundBinding
