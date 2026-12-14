module
public import FormalProof4FHE.HasteBoots.WhirVeilBatch
public import FormalProof4FHE.HasteBoots.WhirMainStages

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirVeilWire
open WhirGoldFour (K)
open WhirMainStages (tailOf)
open WhirStageWire (Codec frame decode decode_frame ext vec)
open WhirMultiProof (Quartic extValue)
open WhirJointBatch (main)
open WhirFoldTransfer (layout)
open WhirVeilBatch (Verify Payload tag)
open WhirAuxLinear (poly)
open WhirSharedMachine (shared history)
open WhirPriorScalars (rate)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
open scoped Classical
noncomputable section

def pair (c d : Codec) : Codec where
  Val := c.Val × d.Val
  zero := (c.zero,d.zero)
  write x := c.write x.1 ++ d.write x.2
  fixed x y := by
    rw [List.length_append,List.length_append,c.fixed x.1 y.1,d.fixed x.2 y.2]
  read xs :=
    let n := (c.write c.zero).length
    (c.read (xs.take n),d.read (xs.drop n))
  roundtrip x := by
    simp only [c.fixed c.zero x.1,List.take_left,List.drop_left,
      c.roundtrip x.1,d.roundtrip x.2]

/- The query byte string is taken at the end of the first index request.
Each distinct block contributes two consecutive evaluations. -/
variable (key : Input)
def blocks := (WhirShiftBytes.indices 19 106 key).mergeSort.dedup
def count := (blocks key).length * 2

theorem cap : count key ≤ 212 := by
  have le := (List.dedup_sublist (WhirShiftBytes.indices 19 106 key).mergeSort).length_le
  rw [List.length_mergeSort,WhirShiftBytes.indices,NativeIndexRequest.ordered_length] at le
  exact Nat.mul_le_mul_right 2 le

theorem small (j : ℕ) (h : j ∈ blocks key) : j < 2^19 := by
  rw [blocks,List.mem_dedup,List.mem_mergeSort] at h
  exact NativeIndexRequest.ordered_bounded (2^19) 106 (WhirGateWire.tailBytes (106*8) key)
    (by decide +kernel) _ h

def block (i : Fin (blocks key).length) : Fin (2^19) :=
  ⟨(blocks key).get i,small key _ ((blocks key).get_mem i)⟩

theorem unique : Function.Injective (block key) := by
  intro i j h
  exact (List.nodup_iff_injective_get.mp (show (blocks key).Nodup from List.nodup_dedup _)) (congrArg Fin.val h)

def cell (i : Fin (count key)) : Fin (2^20) :=
  let t : Fin (blocks key).length × Fin 2 := finProdFinEquiv.symm i
  layout 19 1 (block key t.1,t.2)

theorem cells : Function.Injective (cell key) := by
  intro i j h
  let f : Fin (blocks key).length × Fin 2 ≃ Fin (count key) := finProdFinEquiv
  have same := (layout 19 1).injective h
  obtain ⟨h1,h2⟩ := Prod.mk.inj same
  exact f.symm.injective (Prod.ext (unique key h1) h2)

def points (i : Fin (count key)) := main.xs (cell key i)

theorem distinct : Function.Injective (points key) := main.distinct.comp (cells key)

def codec := pair (vec ⟨count key,(cap key).trans_lt (by decide)⟩ (fun _ => ext))
  (vec 227 (fun _ => ext))
abbrev Proof := Fin (count key) → Quartic
def label := utf8 "LiftWHIR VEIL 2026-448 batch tail v1"
def message (y : Proof key) (quot : Fin 227 → Quartic) := frame (codec key) label (y,quot)

def payload (tail : Fin 228 → K) (y : Proof key) (quot : Fin 227 → Quartic) : Payload :=
  ⟨tail,fun i => extValue (quot i),count key,cap key,points key,fun i => extValue (y i)⟩

variable (tailEnd queryEnd : ℕ)

def build (bytes prior pre : Input) :=
  let p := decode (codec bytes) pre
  payload bytes (tailOf prior) p.1 p.2

def read (pre : Input) := build (pre.take queryEnd) (pre.take tailEnd) pre

theorem build_frame (past before : Input) (p : (codec key).Val) :
    build key past (before ++ frame (codec key) label p) =
      payload key (tailOf past) p.1 p.2 := by
  unfold build
  rw [decode_frame]

theorem parsed (past shift : Input) (y : Proof key) (quot : Fin 227 → Quartic)
    (early : past <+: key) (tl : past.length = tailEnd) (ql : key.length = queryEnd) :
    read tailEnd queryEnd (key ++ shift ++ message key y quot) =
      payload key (tailOf past) y quot := by
  subst tailEnd queryEnd
  have cuts : (key ++ shift ++ message key y quot).take key.length = key :=
    (List.prefix_iff_eq_take.mp ((List.prefix_append key shift).trans
      (List.prefix_append _ _))).symm
  have old := (List.prefix_iff_eq_take.mp (early.trans ((List.prefix_append key shift).trans
    (List.prefix_append _ (message key y quot))))).symm
  unfold read
  rw [cuts,old]
  exact build_frame key past (key ++ shift) (y,quot)

variable {S R : Type} (pr : Digest) (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def Sound (w : World) :=
  ∀ (past key shift post : Input) (y : Proof key) (quot : Fin 227 → Quartic) (z : K),
    past <+: key → past.length = tailEnd → key.length = queryEnd →
    WhirGamma.completed pr tag (key ++ shift ++ message key y quot) post z
      (shared w) (history step q start w).2 →
    Verify (poly (tailOf past)) (poly (fun i => extValue (quot i))) (points key)
      (fun i => extValue (y i)) z →
    ∀ i, (poly (tailOf past)).eval (points key i) = extValue (y i)

theorem sound :
    ∃ e : Set World, law e ≤ rate q 438 ∧
      ∀ w ∉ e, Sound tailEnd queryEnd pr step start q w := by
  obtain ⟨e,sz,good⟩ := WhirVeilBatch.sound pr step start q
    (r := 0) Fin.elim0 (fun pre _ => read tailEnd queryEnd pre)
  refine ⟨e,sz,?_⟩
  intro w ne past key shift post y quot z early tl ql done ok
  have h := good w ne _ _ _ done Fin.elim0 (fun i => Fin.elim0 i)
  rw [parsed key tailEnd queryEnd past shift y quot early tl ql] at h
  exact h ok (distinct key)

open WhirCosetEvaluation (inverses)
open WhirCosetFold (fold)
open WhirMainInner (Batch corrected)

def index (i : Fin (blocks key).length) (j : Fin 2) : Fin (count key) :=
  finProdFinEquiv (i,j)

theorem address (i : Fin (blocks key).length) (j : Fin 2) :
    cell key (index key i j) = layout 19 1 (block key i,j) := by
  unfold cell index
  rw [Equiv.symm_apply_apply]

theorem sampled {w : World} {log : List Observation} {tr : Transcript}
    {nonce : WhirJointQueries.Nonce} {g : ℕ} {a : WhirProofRounds.Queries}
    (ok : WhirForkExecution.Passed w log (WhirProofRounds.draw tr nonce g 19 106) a) :
    blocks a.post.input = (WhirJointQueries.positions a.seed nonce 19 106 w).mergeSort.dedup := by
  rw [blocks,(WhirShiftBytes.queries 19 106 ok).2,(WhirProofRounds.drawn ok).2.2.2.1]

variable (raw : Fin (blocks key).length → Fin 2 → K) (y : Proof key) (gen : K) (alpha : Fin 1 → K)

def response : Fin (2^19) → K :=
  Function.extend (block key) (fun i => fold (inverses gen 1 (block key i)) 1
    (fun j => raw i j - points key (index key i j) ^ (2^18) * extValue (y (index key i j)))
    alpha) (fun _ => 0)

theorem agrees (v : Batch)
    (auth : ∀ i j, raw i j = v.row.1 (cell key (index key i j)))
    (correct : ∀ i, (poly v.tail).eval (points key i) = extValue (y i))
    (j : Fin (2^19)) (mem : j.val ∈ blocks key) :
    fold (inverses gen 1 j) 1 (fun l => corrected v (layout 19 1 (j,l))) alpha =
      response key raw y gen alpha j := by
  obtain ⟨i,h⟩ := List.mem_iff_get.mp mem
  have eq : block key i = j := Fin.ext h
  subst j
  rw [response,(unique key).extend_apply]
  congr 1
  funext l
  rw [auth,← correct,points,address]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirVeilWire
