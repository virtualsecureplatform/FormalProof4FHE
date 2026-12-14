module
public import FormalProof4FHE.HasteBoots.WhirInstanceFrame

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOpeningRows
open WhirGoldFour (K basis basis_power)
open WhirMultiProof (Cache Raw Quartic Verified plain extValue baseValue rows mixed)
open WhirGroupSlots (Info Row Blocks Checked Table authenticated cells)
open WhirBatchBridge (base)
open WhirCacheAgreement (Commitments All)
open WhirInstanceFrame (snoc weighted)
open WhirCosetEvaluation (fold_mix inverses)
open WhirCosetFold (fold)
open WhirAuxLinear (combine)
open WhirAuxMask (Opens frozenMask)
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)
open Finset
noncomputable section

abbrev Flat := ℕ → Fin 16 → Raw
def lanes (m : Flat) (pos : ℕ) (i j : Fin 4) := m pos ⟨i.val*4+j.val,by omega⟩
def lift (v : Raw) : K := algebraMap Goldilocks K (baseValue v)
def generator := AdjoinRoot.root WhirGoldFour.quartic

theorem packed (a : Quartic) : extValue a = combine (fun i => lift (a i)) generator := by
  rw [extValue,Module.Basis.equivFun_symm_apply,combine]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def,basis_power,mul_comm]
  rfl

variable (w eta : K) (alpha : Fin 2 → K) (b : Blocks) (m : Flat) (l : Fin (2^15))

def folded (v : Fin 4 → Raw) :=
  fold (inverses w 2 l) 2 (fun j => lift (v j)) alpha

def maskFold := ∑ i : Fin 4, basis i * folded w alpha l (lanes m l.val i)

theorem folded_mask :
    fold (inverses w 2 l) 2 (fun j => extValue (fun i => lanes m l.val i j)) alpha =
    maskFold w alpha m l := by
  simp only [packed]
  have mix := fold_mix (m := 4) (inverses w 2 l) 2 (fun i j => lift (lanes m l.val i j)) alpha generator
  apply mix.trans
  simp only [combine,maskFold,folded,basis_power,generator]

def value :=
  weighted (fun i => folded w alpha l (b i l.val)) eta + eta^4 * maskFold w alpha m l

variable {d : Info} {t : Table} {old final : Cache} {c : Commitments} {js : List ℕ}
    {root : Digest} {aux : List Digest}

structure Accepted (d : Info) (t : Table) (c : Commitments) (final : Cache)
    (root : Digest) (js : List ℕ) : Prop where
  group : Checked d t c final b js
  mask : ∃ path, Verified (fun i => plain c.ctx i) (lanes m) final root 15 js path

theorem mix_eq (z : K) (held : All c old final) (safe : Opens old final root)
    (ok : Accepted b m d t c final root js) (hit : l.val ∈ js) :
    fold (inverses w 2 l) 2 (mixed (base c old) (frozenMask old root z).proof c.ctx eta l)
      alpha = value w eta alpha b m l := by
  obtain ⟨path,proof⟩ := ok.mask
  have maskAt := safe c.ctx (lanes m) js path proof l.val hit
  have rowAt (u : Row) := (authenticated d held ok.group u).2 l.val hit
  let v : Fin 5 → Fin 4 → K := Fin.snoc (fun i j => lift (b i l.val j))
    (fun j => extValue (fun i => lanes m l.val i j))
  have eq (j : Fin 4) :
      rows (base c old) (frozenMask old root z).proof c.ctx 15 l j = fun i => v i j := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp only [v,rows,Fin.snoc_last]
      change extValue (fun i => (WhirMultiProof.word (fun idx => plain c.ctx idx)
        0 old root 15 l.val : Fin 4 → Fin 4 → Raw) i j) = _
      rw [maskAt]
    · simp only [v,rows,Fin.snoc_castSucc]
      change lift (cells c old a l.val j) = _
      rw [rowAt]
  unfold mixed
  simp only [eq]
  have mix := fold_mix (m := 5) (inverses w 2 l) 2 v alpha eta
  apply mix.trans
  have out : (fun i => fold (inverses w 2 l) 2 (v i) alpha) =
      Fin.snoc (fun i => folded w alpha l (b i l.val)) (maskFold w alpha m l) := by
    funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [show v (Fin.last 4) = _ from Fin.snoc_last _ _]
      exact folded_mask w alpha m l
    · rw [show v a.castSucc = _ from Fin.snoc_castSucc _ _ _]
      rw [Fin.snoc_castSucc]
      rfl
  rw [out,snoc]
  rfl

open WhirJointQueries (positions positions_eq observe queryInput powInput)
open WhirOodBinding (Ticket Linked put)
open WhirSharedSumcheck (State Shift)
open WhirMachinePrefixes (powPass)
open InputIndexedOracle (World block)
open WhirCosetEvaluation (domain)
open NativeIndexRequest (typedDraws)

variable {r bits depth arity g : ℕ} (a : Ticket r bits arity) (u : World) (num : ℕ)

def drawn := typedDraws bits num
    (WhirJointQueries.raw (observe (powInput a.seed a.nonce) (queryInput a.seed a.nonce num) num u))

def unique := (positions a.seed a.nonce bits num u).mergeSort.dedup

theorem sampled (j : ℕ) : j ∈ unique a u num ↔ ∃ h, (drawn a u num h).val = j := by
  unfold unique drawn
  rw [positions_eq]
  rw [List.mem_dedup,List.mem_mergeSort,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩

/-- The Merkle proof is on unique queries. The shift includes one entry
per draw, after the OOD point, including repeats. -/
def constraints (depth : ℕ) (response : Fin (2^bits) → K) (s : State K) : Shift :=
  ⟨depth,num+1,Fin.cons a.z (fun i => domain (w^(2^arity)) bits (drawn a u num i)),
   Fin.cons a.y (fun i => response (drawn a u num i)),s⟩

def Pow (g : ℕ) := a.seed.1.length = 32 ∧
  powPass (2^(24-g)) (block u (powInput a.seed a.nonce) 0 64)

theorem linked (response : Fin (2^bits) → K) (s : State K) (sz : s.size = 2^depth)
    (pow : Pow a u g)
    (agrees : ∀ j : Fin (2^bits), j.val ∈ unique a u num →
      fold (inverses w arity j) arity (a.word j) a.alpha = response j) :
    Linked w num g depth a u (constraints w a u num depth response s) := by
  refine ⟨pow.1,pow.2,rfl,sz,⟨(0 : Fin (num+1)),rfl,?_,?_⟩,?_⟩
  · simp [constraints]
  · simp [constraints]
  · intro j hj
    obtain ⟨i,hi⟩ := (sampled a u num j).mp hj
    refine ⟨drawn a u num i,i.succ,hi,by simp,?_,?_⟩
    · simp [constraints]
    · rw [agrees _ (by rw [hi]; exact hj)]
      simp [constraints]

theorem update (response : Fin (2^bits) → K) (s : State K) (row : ℕ → K) (gamma : K) :
    (constraints w a u num depth response (put s row)).next gamma =
      put ((constraints w a u num depth response s).next gamma) row := rfl

open WhirOodBinding (Edge Node ShiftTrace BlockTrace Connects coverage row pointTag)
open WhirFoldTransfer (Draws vertices)
open WhirPriorScalars (Ready)
open WhirSharedMachine (history shared)
open NativeTranscript (Observation)

variable {S R : Type} {q : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q bits arity depth num g)

structure Execution (ticket : Ticket c.r bits arity) (initial endState : State K)
    (response : Fin (2^bits) → K) (gamma : K) : Prop where
  pow : Pow ticket u g
  ready : Ready c.profile ticket.pre c.plan u ticket.view
  point : ∃ post, WhirGamma.completed c.profile pointTag ticket.pre post ticket.z (shared u)
    (history step q start u).2
  covered : coverage step start q c.dst c.pick num ticket u
  draws : Draws c.profile c.plan c.read u (history step q start u).2 arity
    (vertices (inverses c.w arity) ticket.word) ticket.alpha
  sums : BlockTrace step start q c.profile c.plan c.states c.msg u (c.src ticket.word)
    ticket.alpha initial endState
  shift : ∀ i, let dst := c.dst ticket.pre ticket.view
    dst.near (row dst i) → ShiftTrace step start q c.profile c.plan c.shifts u i
      (constraints c.w ticket u num depth response (put endState (row dst i))) gamma

def destination (ticket : Ticket c.r bits arity) (endState : State K)
    (response : Fin (2^bits) → K) (gamma : K) : Node depth :=
  ⟨c.dst ticket.pre ticket.view,(constraints c.w ticket u num depth response endState).next gamma⟩

theorem connects (ticket : Ticket c.r bits arity) (initial endState : State K)
    (response : Fin (2^bits) → K) (gamma : K)
    (run : Execution u num step start c ticket initial endState response gamma)
    (agrees : ∀ j : Fin (2^bits), j.val ∈ unique ticket u num →
      fold (inverses c.w arity j) arity (ticket.word j) ticket.alpha = response j) :
    Connects step start q c u ⟨c.src ticket.word,initial⟩ (destination u num c ticket endState response gamma) := by
  refine ⟨ticket,endState,rfl,rfl,run.sums,?_⟩
  intro i near
  let dst := c.dst ticket.pre ticket.view
  let base := put endState (row dst i)
  refine ⟨constraints c.w ticket u num depth response base,gamma,?_,run.shift i near,rfl,rfl⟩
  exact ⟨run.ready,run.point,run.covered,run.draws,linked c.w ticket u num response base run.sums.1 run.pow agrees⟩

open WhirMultiProof (ExtProof extWord ext_binding)
def extValueAt (ticket : Ticket c.r bits arity) (blocks : ℕ → Fin (2^arity) → Quartic)
    (i : Fin (2^bits)) :=
  fold (inverses c.w arity i) arity (fun j => extValue (blocks i.val j)) ticket.alpha

theorem ext_connects (ticket : Ticket c.r bits arity) (initial endState : State K)
    (blocks : ℕ → Fin (2^arity) → Quartic) (gamma : K)
    {ctx : Digest} {round : ℕ}
    (word : ticket.word = extWord ctx round old root bits arity)
    (ok : ExtProof ctx round old final root bits blocks (unique ticket u num) aux)
    (run : Execution u num step start c ticket initial endState (extValueAt num c ticket blocks) gamma) :
    Connects step start q c u ⟨c.src ticket.word,initial⟩
      (destination u num c ticket endState (extValueAt num c ticket blocks) gamma) := by
  refine connects u num step start c ticket initial endState _ gamma run ?_
  intro i hi
  rw [word,ext_binding ok.1 ok.2 i hi]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirOpeningRows
