module
public import FormalProof4FHE.HasteBoots.HayateKeyGroup

@[expose] public section
/-!
# Recovering all members of a preprocessed public-key group

The verifier accepts variable groupings elsewhere. For the keys,
the recorded header digest fixes the exact descriptor, including
the distinction between a singleton and a larger group. Distinct
slots in the verifier's table map then fix the row coordinates.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyShape

open NativeRootMessage (Digest)
open WhirMultiProof (Cache Descriptor Collision)
open WhirTableSlots (Tables Valid key slot count table member own)
open WhirTableRows (height group localRow offset)
open HayateInitial (Source)
open HayateKeyGroup (desc)
open HayateRoots (header)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {r b : ℕ} {lift : Bool} {s : Source lift b r} (p : s.Proof)
    {db : Cache} {ix : List ℕ}

theorem identified (free : ¬ Collision db) (ok : p.check db ix) (i : Fin s.count)
    (d : Descriptor) (e : db (header s.layout.lift s.layout.ctx d) = some (s.layout.commit i)) :
    p.desc i = d := by
  let t := s.layout.commit i
  have good : WhirMultiProof.Safe db db t 0 :=
    ⟨free,by rintro ⟨_,_,_,h,ne⟩; exact ne h⟩
  have mem : t ∈ WhirMultiProof.targets db t 0 :=
    WhirMultiProof.target_mem (h := 0) (i := 0) le_rfl (by decide)
  rw [← HayatePins.fixed p (fun _ _ h => h) free ok]
  exact congrArg Prod.snd (WhirMultiProof.resolve_eq good (HayateRoots.recovered s.layout.lift)
    (0,WhirMultiProof.standalone t) (s.layout.ctx,d) mem e)

variable {n g h cap : ℕ} (a : Tables n) (valid : Valid a cap)
    (size : g < 2^32) (large : 1 < g) (t : Digest) (idx : Fin g → Fin n)
    (metaEq : ∀ i, a.desc (idx i) = desc size t i)
    (rows : ∀ i, a.rows (idx i) = h)

include metaEq
theorem slots (i : Fin g) : count a (idx i) = g ∧ slot a (idx i) = i.val := by
  simp only [count,slot,metaEq,desc,and_self]

include large
theorem common (i : Fin g) : key a (idx i) = .inr t := by
  rw [key,ite_eq_right (by rw [(slots a size t idx metaEq i).1]; omega),metaEq]
  rfl

theorem position (i : Fin g) (j : Fin (count a (idx i))) :
    table a valid (idx i) j = idx (j.cast (slots a size t idx metaEq i).1) := by
  have mem := member a valid (idx i) j
  apply valid.distinct
  · rw [mem.1,common a size large t idx metaEq,common a size large t idx metaEq]
  rw [mem.2,(slots a size t idx metaEq _).2]
  rfl

include rows
theorem heights (i : Fin g) (j : Fin (count a (idx i))) : height a valid (idx i) j = h := by
  rw [height,position a valid size large t idx metaEq,rows]

theorem width (i : Fin g) : (group a valid (idx i)).rows = g*h := by
  simp only [group,heights a valid size large t idx metaEq rows,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,(slots a size t idx metaEq i).1]

theorem localIndex (i : Fin g) (j : Fin (a.rows (idx i))) :
    (localRow a valid (idx i) j).val = i.val*h + j.val := by
  rw [WhirTableRows.local_offset]
  simp only [offset,heights a valid size large t idx metaEq rows,Finset.sum_const,smul_eq_mul]
  rw [Finset.card_univ,Fintype.card_fin]
  change slot a (idx i)*h+j.val = _
  rw [(slots a size t idx metaEq i).2]

end
end FormalProof4FHE.HasteBoots.HayateKeyShape
