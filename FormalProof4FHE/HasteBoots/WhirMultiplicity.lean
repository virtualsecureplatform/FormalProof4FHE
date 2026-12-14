module
public import FormalProof4FHE.HasteBoots.WhirForkVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMultiplicity
open WhirGoldFour (K basis)
open WhirOtp (Terms Memory pad block scaled eval joined eval_joined eval_block eval_scaled)
open WhirStageWeights (blind usable dense install Fits layout eval_append fits_append fits_block install_eval)
open WhirAuxLinear (Equation)
open Finset
noncomputable section

structure Group (length : ℕ) where
  start : ℕ
  rows : ℕ
  fits : start + rows ≤ length
  denom : Fin rows → K

structure Slot (count : ℕ) where
  group : Fin count
  offset : ℕ
  masked : K

/-- Repetitions may revisit the same table segment. -/
structure Registration where
  length : ℕ
  off : ℕ
  capacity : off + length + 4 ≤ usable
  count : ℕ
  groups : Fin count → Group length
  delta : K
  slots : ℕ
  sums : Fin slots → Slot count

variable (r : Registration)
def scale (i : Fin r.count) := r.delta ^ (i.val+1)

def column (g : Fin r.count) (j : Fin r.length) :=
  let a := r.groups g
  ∑ t : Fin a.rows, if a.start + t.val = j.val then (a.denom t)⁻¹ else 0

def weight (j : Fin r.length) := ∑ g, scale r g * column r g j
def terms (off : ℕ) : Terms := List.ofFn fun j : Fin r.length => (off+j.val,weight r j)
def vector (stage : Fin 4) := install (terms r 0 ++ block r.length) (blind stage)

def sumTerms (i : Fin r.slots) :=
  scaled (-scale r (r.sums i).group) (block (r.sums i).offset)

def equation (claim : K) : Equation :=
  ⟨-claim + ∑ i, scale r (r.sums i).group * (r.sums i).masked,
    joined (sumTerms r) ++ terms r r.off ++ block (r.off+r.length),[]⟩

theorem fit (stage : Fin 4) : Fits (blind stage) (terms r 0 ++ block r.length) := by
  have cap := r.capacity
  have le := (layout stage).2.1
  apply fits_append _ (fits_block (by omega))
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change 0 + i.val < _
  omega

theorem entries (mem : Memory) (off : ℕ) :
    eval mem (terms r off) = ∑ j : Fin r.length, mem (off+j.val) • weight r j := by
  rw [eval,terms,List.map_ofFn,List.sum_ofFn]
  rfl

theorem opening (mem : Memory) (stage : Fin 4) :
    (∑ j ∈ range (2^15), mem j • vector r stage j) =
      pad mem (blind stage) + ((∑ j : Fin r.length, mem j.val • weight r j) + pad mem r.length) := by
  have le := (layout stage).2.2
  rw [vector,install_eval mem (fit r stage) (by omega),eval_append,entries,eval_block]
  simp only [zero_add]

def lhs (aux : Memory) :=
  ∑ i, scale r (r.sums i).group * ((r.sums i).masked - pad aux (r.sums i).offset)

theorem emitted (aux gate : Memory) (claim : K) :
    (equation r claim).value aux gate =
      -claim + lhs r aux + (∑ j : Fin r.length, aux (r.off+j.val) • weight r j) +
      pad aux (r.off+r.length) := by
  have empty : eval gate [] = 0 := rfl
  simp only [Equation.value,equation,eval_append,eval_joined,sumTerms,eval_scaled,eval_block,
    neg_mul,sum_neg_distrib,entries,empty,lhs,mul_sub,sum_sub_distrib]
  ring

def rhs (aux mult : Memory) (g : Fin r.count) :=
  let a := r.groups g
  ∑ t : Fin a.rows, (mult (a.start+t.val) - aux (r.off+(a.start+t.val))) • (a.denom t)⁻¹

theorem group_sum (aux mult : Memory) (g : Fin r.count) :
    (∑ j : Fin r.length, (mult j.val - aux (r.off+j.val)) • column r g j) = rhs r aux mult g := by
  let a := r.groups g
  simp only [column,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let pos : Fin r.length := ⟨a.start+t.val,(Nat.add_lt_add_left t.isLt a.start).trans_le a.fits⟩
  rw [sum_eq_single pos]
  · rw [ite_eq_left (show (r.groups g).start+t.val = pos.val from rfl)]
  · intro j _ ne
    rw [ite_eq_right (show ¬ (r.groups g).start+t.val = j.val from fun h => ne (Fin.ext h.symm)),smul_zero]
  · exact fun no => False.elim (no (mem_univ _))

theorem weighted (aux mult : Memory) :
    (∑ j : Fin r.length, mult j.val • weight r j) -
        (∑ j : Fin r.length, aux (r.off+j.val) • weight r j) =
      ∑ g, scale r g * rhs r aux mult g := by
  rw [← sum_sub_distrib]
  simp only [← sub_smul]
  simp only [weight,Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [← group_sum,Finset.mul_sum]
  exact sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm

/-- The two blinding blocks remain in the constant coefficient. -/
def Balanced (stage : Fin 4) (aux mult : Memory) :=
  pad mult (blind stage) + pad mult r.length - pad aux (r.off+r.length) +
    (∑ g, scale r g * rhs r aux mult g) = lhs r aux

theorem balance (stage : Fin 4) (aux gate mult : Memory) (claim : K)
    (diag : (∑ j ∈ range (2^15), mult j • vector r stage j) = claim)
    (reg : (equation r claim).value aux gate = 0) :
    Balanced r stage aux mult := by
  rw [emitted,← diag,opening] at reg
  rw [Balanced,← weighted]
  linear_combination -reg

open WhirStageWeights (fits_joined fits_scaled matrix_range)
open WhirGateLayout (Circuit terminal)
open WhirGateCubic (Correct)
open WhirGateLoop (result)
open WhirAuxWire (Pair)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire Output Machine Result stage inst pipeline)
open WhirForkExecution (Check)
open WhirForkPath (Public)
open WhirSharedMachine (history)
open WhirCacheAgreement (oldAt)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (pack)
open WhirMultiProof (extValue)
open WhirEtaBase (Extraction cross)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open MeasureTheory

theorem equation_fits (claim : K) (cap : ∀ i, (r.sums i).offset + 4 ≤ usable) :
    Fits usable (equation r claim).aux := by
  apply fits_append _ (fits_block r.capacity)
  apply fits_append (fits_joined (fun i => fits_scaled _ (fits_block (cap i))))
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change r.off + i.val < usable
  have := r.capacity
  omega

variable {n m k g : ℕ}

structure Lookup (n m k : ℕ) where
  template : Circuit n m k
  br : Registration
  ks : Registration
  brCap : ∀ i, (br.sums i).offset + 4 ≤ usable
  ksCap : ∀ i, (ks.sums i).offset + 4 ≤ usable
  brIndex : Fin n
  ksIndex : Fin n
  distinct : brIndex ≠ ksIndex
  claims : Pair

variable (l : Lookup n m k)

/-- Preserve the equation order and fill the two registered positions. -/
def equations (i : Fin n) :=
  if i = l.brIndex then equation l.br (extValue (l.claims 0))
  else if i = l.ksIndex then equation l.ks (extValue (l.claims 1))
  else l.template.equations i

def circuit : Circuit n m k :=
  { l.template with
    equations := equations l
    aux := by
      intro i
      unfold equations
      split
      · exact equation_fits _ _ l.brCap
      split
      · exact equation_fits _ _ l.ksCap
      exact l.template.aux i
    gate := by
      intro i
      unfold equations
      split
      · exact fun _ h => False.elim (List.not_mem_nil h)
      split
      · exact fun _ h => False.elim (List.not_mem_nil h)
      exact l.template.gate i }

variable (ctx : Digest) (spec : Parent → Lookup n m k)
def publicData : Public n m k :=
  ⟨ctx,fun a => circuit (spec a),fun a => vector (spec a).br 1,fun a => vector (spec a).ks 2⟩

variable [NeZero k]
theorem diagonals (a : Parent) (p : Wire k) (o : Output k) (mem : Fin 4 → Memory)
    (linked : p.mult = (spec a).claims)
    (opened : let d := stage (publicData ctx spec) a p o.batch o.lin o.fold
              (WhirEtaBase.matrix 15 mem d.weights d.sent).actual = d.sent)
    (checks : ∀ j, ((circuit (spec a)).equations j).value (mem 0) (mem 3) = 0) :
    Balanced (spec a).br 1 (mem 0) (mem 1) ∧ Balanced (spec a).ks 2 (mem 0) (mem 2) := by
  let d := stage (publicData ctx spec) a p o.batch o.lin o.fold
  have diag (j : Fin 4) : (∑ i ∈ range (2^15), mem j i • d.weights j i) = d.sent j j :=
    (matrix_range 15 mem d.weights d.sent j j).symm.trans (congrFun (congrFun opened j) j)
  have br := checks (spec a).brIndex
  have ks := checks (spec a).ksIndex
  simp only [circuit,equations,ite_true,Ne.symm (spec a).distinct,ite_false] at br ks
  constructor
  · apply balance _ _ _ _ _ _ _ br
    rw [← linked]
    exact diag 1
  · apply balance _ _ _ _ _ _ _ ks
    rw [← linked]
    exact diag 2

structure Body (k : ℕ) where
  gates : WhirForkExecution.Gate k
  cross : WhirAuxWire.Cross
  groups : WhirGroupSlots.Info
  flags : WhirClaimWords.Flags
  root : Digest
  mask : WhirMultiProof.Quartic
  proof : WhirProofLoop.Proof

variable (before : Check (Parent × Body k))

def prepare : Check (Parent × Wire k) :=
  WhirForkExecution.next before fun (a,b) =>
    .pure (some (a,⟨(spec a).claims,b.gates,b.cross,b.groups,b.flags,b.root,b.mask,b.proof⟩))

omit [NeZero k] in
theorem linked {w : World} {log : List NativeTranscript.Observation} {a : Parent} {p : Wire k}
    (h : WhirForkExecution.Passed w log (prepare spec before) (a,p)) :
    p.mult = (spec a).claims := by
  obtain ⟨⟨x,b⟩,_,rest⟩ := WhirForkExecution.split h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (WhirForkExecution.returned rest)
  rfl

variable (pr : Digest) (q fuel : ℕ) (after : Parent → Wire k → Output k → Check Unit)

theorem machine
    (markers : Fin 8 → WhirAuthenticatedChain.Slot (Machine k) (Option (Result k)))
    (cfg : WhirFinalPath.Setup (Machine k) (Option (Result k)) q g) (hq : q ≤ 2^128) :
    ∃ exc : Set World, law exc ≤ WhirGateTransfer.budget q n + WhirCacheAgreement.risk q ∧
      ∀ w ∉ exc, ∀ (a : Parent) (p : Wire k) (o : Output k),
        let pub := publicData ctx spec
        let program := pipeline pr pub (prepare spec before) fuel after
        let machineStep := @OracleProgramMachine.step (Option (Result k))
        (history machineStep q program w).1 = .inr (some (a,p,o)) →
        let old := oldAt machineStep program q pr etaTag o.preEta w
        let d := stage pub a p o.batch o.lin o.fold
        let i := inst pub a p d o.beta
        let c := circuit (spec a)
        let aux := WhirFinalPath.Setup.build q cfg
        let P := pack i old d o.beta
        WhirForkPath.Evidence machineStep program q markers w aux i old d o.beta o.eta →
        (∀ j, WhirMultiProof.metadata i.commitments.ctx old (i.commitments.roots j) = p.groups j) ∧
        ∃ e : Extraction (P.frame aux.first.toConfig),
          (cross e P.weights P.sent).actual = P.sent ∧
          ((terminal c (result o.batch)).bind (e.base 0) (e.base 3)).Consistent ∧
          (∀ j, (c.equations j).value (e.base 0) (e.base 3) = 0) ∧
          Correct c (e.base 0) (e.base 3) ∧
          Balanced (spec a).br 1 (e.base 0) (e.base 1) ∧
          Balanced (spec a).ks 2 (e.base 0) (e.base 2) := by
  obtain ⟨bad,sz,h⟩ := WhirForkVerifier.machine pr (publicData ctx spec) q (prepare spec before)
    fuel after markers cfg hq
  refine ⟨bad,sz,?_⟩
  intro w out a p o pub program machineStep done old d i c aux P run
  obtain ⟨metadata,e,eq,terminalOk,zero,ok⟩ := h w out a p o done run
  have input := (WhirForkVerifier.segment pr pub q (prepare spec before) fuel after w a p o done).1
  exact ⟨metadata,e,eq,terminalOk,zero,ok,diagonals ctx spec a p o e.base (linked spec before input) eq zero⟩

/-- The table pass starts at one. After truncation the verifier multiplies
every retained coefficient by delta, moving the first group to degree one. -/
theorem shifted (j : Fin r.length) :
    (∑ g : Fin r.count, r.delta ^ g.val * column r g j) * r.delta = weight r j := by
  rw [sum_mul,weight]
  apply sum_congr rfl
  intro g _
  rw [scale,pow_succ,mul_right_comm]

theorem entry (stage : Fin 4) (j : Fin r.length) : vector r stage j.val = weight r j := by
  have cap := r.capacity
  have le := (layout stage).2.1
  have lt : j.val < blind stage := by omega
  rw [vector,install,ite_eq_right (show ¬ (blind stage ≤ j.val ∧ j.val < blind stage+4) by omega)]
  have append : dense (terms r 0 ++ block r.length) j.val =
      dense (terms r 0) j.val + dense (block r.length) j.val := by simp [dense]
  have zero : dense (block r.length) j.val = 0 := by
    unfold dense
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact ite_eq_right (show r.length+i.val ≠ j.val by omega)
  rw [append,zero,add_zero,dense,terms,List.map_ofFn,List.sum_ofFn,sum_eq_single j]
  · simp
  · intro i _ ne
    simp [show i.val ≠ j.val from fun h => ne (Fin.ext h)]
  · simp

end
end FormalProof4FHE.HasteBoots.WhirMultiplicity
