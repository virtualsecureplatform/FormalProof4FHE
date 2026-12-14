module
public import FormalProof4FHE.HasteBoots.WhirMerkleCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuthenticatedChain

open InputIndexedOracle NativeTranscript OracleMachine WhirSharedMachine WhirMultiProof
open NativeRootMessage (Digest)
open WhirMerkleCache WhirOodBinding MeasureTheory

noncomputable section

structure Slot (S R : Type) where
  stop : ℕ → ((S ⊕ R) × List Observation) → Prop
  ctx : ((S ⊕ R) × List Observation) → Digest
  commit : ((S ⊕ R) × List Observation) → Digest
  depth : ℕ
  pos : 0 < depth
  size : depth ≤ 15

structure Snapshot where
  ctx : Digest
  commit : Digest
  old : Cache
  depth : ℕ

variable {S R : Type} (step : S → Command S R) (start : S) (q : ℕ)

def snapshot (p : Slot S R) (u : World) : Snapshot :=
  let i := cut step start p.stop q u
  let h := history step i start u
  ⟨p.ctx h,p.commit h,cache step start i u,p.depth⟩

def Snapshot.good (p : Snapshot) (final : Cache) :=
  0 < p.depth ∧ ¬ Collision p.old ∧
    ¬ Adds p.old final (protectedSet p.ctx p.commit p.depth p.old)

variable {p : Snapshot} {final : Cache}

theorem recover {P : Type} {encode : ℕ → P → Input} {opened : ℕ → P}
    {desc : Descriptor} {indices : List ℕ} {aux : List Digest}
    (h : p.good final) (link : BoundTo p.ctx final p.commit desc)
    (ok : Verified encode opened final desc.tree p.depth indices aux) :
    metadata p.ctx p.old p.commit = desc ∧ Safe p.old final desc.tree p.depth := by
  have top : Safe p.old final p.commit 0 := by
    refine ⟨h.2.1,?_⟩
    rintro ⟨x,d,hd,hf,ho⟩
    have he : d = p.commit := by simpa [targets,frozen] using hd
    exact h.2.2 ⟨x,d,Finset.mem_insert.mpr (.inl he),hf,ho⟩
  have he := bound_descriptor encode opened top h.1 link ok
  refine ⟨he,h.2.1,?_⟩
  rintro ⟨x,d,hd,hf,ho⟩
  exact h.2.2 ⟨x,d,Finset.mem_insert.mpr (.inr (by rwa [he])),hf,ho⟩

variable {k m : ℕ}

theorem group_accept {proof : GroupProof m k} {indices : List ℕ}
    {slot count : Fin (2^32)}
    (h : p.good final) (old : proof.old = p.old)
    (link : BoundTo p.ctx final p.commit ⟨proof.root,slot,count⟩)
    (ok : Verified (fun i => plain p.ctx i) proof.blocks final proof.root p.depth indices proof.aux) :
    metadata p.ctx p.old p.commit = ⟨proof.root,slot,count⟩ ∧
    proof.accepted p.ctx final p.depth indices := by
  obtain ⟨he,hs⟩ := recover h link ok
  exact ⟨he,old.symm ▸ hs,ok⟩

theorem ext_accept {round : ℕ} {blocks : ℕ → Fin (2^k) → Quartic}
    {indices : List ℕ} {aux : List Digest} (h : p.good final)
    (ok : Verified (fun i => ext p.ctx round i) blocks final p.commit p.depth indices aux) :
    ExtProof p.ctx round p.old final p.commit p.depth blocks indices aux := by
  have link : BoundTo p.ctx final p.commit (standalone p.commit) := .inl rfl
  exact ⟨(recover h link ok).2,ok⟩

def cost (q : ℕ) := (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512)

theorem one (slot : Slot S R) :
    law {u | ¬ (snapshot step start q slot u).good (cache step start q u)} ≤ cost q := by
  refine (measure_mono ?_).trans ((adaptive_bound step start
    (fun h => protectedSet (slot.ctx h) (slot.commit h) slot.depth) slot.stop q (2^16) ?_).trans
    (le_refl (cost q)))
  · intro u h
    by_contra he
    exact h ⟨slot.pos,fun c => he (.inl c),fun c => he (.inr c)⟩
  · intro u
    exact (protected_card _ _ _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ slot.size))

variable {n g : ℕ} (slots : Fin n → Slot S R)

def All (u : World) :=
  ∀ i, (snapshot step start q (slots i) u).good (cache step start q u)

theorem many : law {u | ¬ All step start q slots u} ≤ (n : ENNReal) * cost q := by
  let e (i : Fin n) := {u | ¬ (snapshot step start q (slots i) u).good (cache step start q u)}
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law e).trans ?_)
  · intro u h
    exact Set.mem_iUnion.mpr (not_forall.mp h)
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => one step start q (slots i))

theorem combined (cfg : Auxiliary S R q g) :
    ∃ exc : Set World, law exc ≤
      (q : ENNReal) * (1 / 2^168) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128) + n * cost q ∧
      ∀ u ∉ exc, All step start q slots u ∧ ∀ x, Chain step start q cfg u x → x.ok := by
  obtain ⟨e,sz,ok⟩ := chain step start q cfg
  refine ⟨e ∪ {u | ¬ All step start q slots u},(measure_union_le _ _).trans
    (add_le_add (sz.trans (chain_numeric q)) (many step start q slots)),?_⟩
  intro u out
  exact ⟨Classical.byContradiction fun h => out (.inr h),ok u (fun h => out (.inl h))⟩

theorem eight_cost (hn : n ≤ 8) (hq : q ≤ 2^128) :
    (n : ENNReal) * cost q ≤ (q : ENNReal) * (1 / 2^381) := by
  have hm : max q (2^16) ≤ 2^128 := max_le hq (by decide +kernel)
  have hd : ((max q (2^16) : ℕ) : ENNReal) ≤ 2^128 := by exact_mod_cast hm
  have he : (n : ENNReal) ≤ 8 := by exact_mod_cast hn
  unfold cost
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul he (ENNReal.div_le_div_right hd _) bot_le bot_le).trans ?_) bot_le
  apply le_of_eq
  rw [← mul_div_assoc,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
    (by positivity) (by finiteness)]
  rw [show (8 : ENNReal) = 2^3 by norm_num, ← pow_add, mul_one, ← pow_add]

theorem auxiliary (cfg : Auxiliary S R q g) (hn : n ≤ 8) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤
      (q : ENNReal) * (1 / 2^168 + 1 / 2^381) + ((q+1 : ℕ) : ENNReal) * (1 / 2^128) ∧
      ∀ u ∉ exc, All step start q slots u ∧ ∀ x, Chain step start q cfg u x → x.ok := by
  obtain ⟨e,sz,h⟩ := combined step start q slots cfg
  refine ⟨e,sz.trans ?_,h⟩
  rw [mul_add,add_right_comm]
  exact add_le_add (add_le_add le_rfl (eight_cost q hn hq)) le_rfl

end
end FormalProof4FHE.HasteBoots.WhirAuthenticatedChain
