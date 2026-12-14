module
public import FormalProof4FHE.HasteBoots.WhirVeilOffsets

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainColumns
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageReader (Spec Message pre read)
open WhirMainStages (opening)
open WhirMultiProof (Cache Collision Safe Verified binding word extValue baseValue Descriptor)
open WhirLiftCache (Groups Block column column_inj bound words sampled)
open WhirVeilWire (blocks block cell index address)
open WhirFoldTransfer (layout)
open WhirStageWire (masked)
open WhirLiftBatch (unblind)
open WhirAgreement (mix)
open WhirPulled (lift)
noncomputable section

variable {g r p : ℕ} (G : Groups g r)

structure Columns where
  vals : ∀ i, ℕ → Block (G.group i).rows 1
  desc : Fin g → Descriptor
  paths : Fin g → List Digest
  mask : ℕ → Block 4 1
  aux : List Digest

variable (c : Columns G) (final : Cache) (ctx root : Digest) (key : Input)

def Checked :=
  (∀ i, final (bound (G.group i).ctx (c.desc i)) = some (G.group i).commit ∧
    Verified (column (G.group i).ctx) (c.vals i) final (c.desc i).tree 19 (blocks key) (c.paths i)) ∧
  Verified (column ctx) c.mask final root 19 (blocks key) c.aux

def mask (final : Cache) (ctx root : Digest) (j : Fin (2^20)) :=
  let l := (layout 19 1).symm j
  let b : Block 4 1 := word (column ctx) 0 final root 19 l.1.val
  extValue (fun d => b d l.2)

def combined (t : Fin r → K) (i : Fin (blocks key).length) (j : Fin 2) :=
  let a := (block key i).val
  extValue (fun d => c.mask a d j) +
    ∑ h : Fin r, t h * lift (baseValue (c.vals (G.row h).1 a (G.row h).2 j))

theorem authenticated (pr : Digest) (spec : Spec p r) (msg : Message spec)
    (unique : ¬ Collision final) (ok : Checked G c final ctx root key)
    (rows : (read spec pr (pre spec msg)).word = words G 19 1 final)
    (init : (read spec pr (pre spec msg)).init.1 = mask final ctx root)
    (i : Fin (blocks key).length) (j : Fin 2) :
    combined G c key msg.out.fold.xs i j =
      (opening spec msg pr).row.1 (cell key (index key i j)) := by
  have mem : (block key i).val ∈ blocks key := (blocks key).get_mem i
  have safe : Safe final final root 19 := by
    refine ⟨unique,?_⟩
    rintro ⟨_,_,_,h,ne⟩
    exact ne h
  have hit := binding _ _ 0 (column_inj _) safe ok.2 _ mem
  have same (h : Fin r) := sampled G h (block key i) j
    ⟨unique,fun ⟨_,_,_,a,b⟩ => b a⟩ _ (ok.1 (G.row h).1).1 _ _ _ (ok.1 (G.row h).1).2 mem
  rw [address]
  simp only [opening,unblind,mix,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
    Prod.fst_sum,Prod.smul_fst,masked,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,rows,init,mask,Equiv.symm_apply_apply,hit,same,combined]

/-- Both the group columns and the four lanes of the mask must open
at the same ordered set of unique block indices. -/
def Supplied (pr : Digest) (spec : Spec p r) (msg : Message spec)
    (raw : Fin (blocks key).length → Fin 2 → K) :=
  ∃ (n : ℕ) (groups : Groups n r) (columns : Columns groups) (context tree : Digest),
    Checked groups columns final context tree key ∧
    (read spec pr (pre spec msg)).word = words groups 19 1 final ∧
    (read spec pr (pre spec msg)).init.1 = mask final context tree ∧
    raw = combined groups columns key msg.out.fold.xs

theorem cells {pr : Digest} {spec : Spec p r} {msg : Message spec}
    {raw : Fin (blocks key).length → Fin 2 → K}
    (unique : ¬ Collision final) (h : Supplied final key pr spec msg raw) :
    ∀ i j, raw i j = (opening spec msg pr).row.1 (cell key (index key i j)) := by
  obtain ⟨_,groups,columns,context,tree,ok,rows,init,rfl⟩ := h
  exact authenticated groups columns final context tree key pr spec msg unique ok rows init

end
end FormalProof4FHE.HasteBoots.WhirMainColumns
