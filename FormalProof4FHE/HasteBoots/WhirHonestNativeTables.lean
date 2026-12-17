module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFold

@[expose] public section
/-! Commit arbitrary nonempty standalone tables, including equal trees in distinct slots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeTables
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirTableSlots (Tables Valid count slot key members table own at_slot)
open WhirTableRows (group concatenate)
open WhirLiftCache (Block column bound)
open WhirMultiProof (Descriptor array)
open WhirHonestTree (digest root)
open WhirHonestCompleteColumns (Bound desc)
open WhirHonestCompleteTables (src)
open WhirTableWire (Layout layout)
noncomputable section

structure Shape (m r : ℕ) where
  rows : Fin m → ℕ
  total : ∑ i, rows i = r
  pos : 0 < m
  sizes : ∀ i, 0 < rows i ∧ rows i ≤ 2^39

variable {m r : ℕ} (s : Shape m r) (w : World) (ctx : Digest)
    (data : ∀ i, ℕ → Block (s.rows i) 1)

def descriptor (i : Fin m) : Descriptor :=
  ⟨root w (column ctx) (data i) 19,0,1⟩

def tables : Tables m :=
  ⟨ctx,s.rows,fun i => digest w (bound ctx (descriptor s w ctx data i)),descriptor s w ctx data⟩

local notation "T" => tables s w ctx data

theorem singleton (i : Fin m) : key T i = .inl i := by
  rw [key,ite_eq_left (show count T i = 1 from rfl)]

theorem valid : Valid T (2^39) := by
  refine ⟨s.pos,s.sizes,fun i => show 0 < (1 : ℕ) by decide,fun _ _ _ => rfl,?_,?_⟩
  · intro i j eq _
    rw [singleton,singleton] at eq
    exact Sum.inl.inj eq
  · intro i
    have eq : members T i = {i} := by
      ext j
      simp [members,singleton]
    rw [eq,Finset.card_singleton]
    rfl

def make : Layout m r := ⟨T,2^39,valid s w ctx data,s.total⟩
local notation "V" => valid s w ctx data
local notation "L" => make s w ctx data

theorem ordered (i : Fin m) (b : ℕ) :
    List.ofFn (concatenate T V data i b) = List.ofFn (data i b) := by
  refine (WhirTableBytes.ordered T V data i b).trans ?_
  let f := fun j : Fin (count T i) => List.ofFn (data (table T V i j) b)
  have eq : List.ofFn f = [f (own T V i)] := by
    change List.ofFn (n := 1) f = _
    exact (show ∀ g : Fin 1 → List (Fin (2^1) → WhirMultiProof.Raw),
      List.ofFn g = [g 0] from fun g => by rw [List.ofFn_succ,List.ofFn_zero]) f
  change (List.ofFn f).flatten = _
  rw [eq,List.flatten_cons,List.flatten_nil,List.append_nil]
  unfold f
  rw [at_slot T V i]

theorem bytes (i : Fin m) (b : ℕ) :
    column ctx b (concatenate T V data i b) = column ctx b (data i b) := by
  have eq := ordered s w ctx data i b
  have len := congrArg List.length eq
  simp only [List.length_ofFn] at len
  unfold column array
  rw [eq,len]

variable (mask : ℕ → Block 4 1)

theorem commitments : (L).tables.desc = desc (layout L) (src L data mask) w := by
  funext i
  have eq : WhirHonestTree.layer w (column ctx) (concatenate T V data i) =
      WhirHonestTree.layer w (column ctx) (data i) := by
    funext b
    unfold WhirHonestTree.layer
    rw [bytes]
  change descriptor s w ctx data i =
    ⟨root w (column ctx) (concatenate T V data i) 19,0,1⟩
  rw [root,eq]
  rfl

theorem boundRoots : Bound (layout L) (src L data mask) w := by
  intro i
  rw [← commitments]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeTables
