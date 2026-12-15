module
public import FormalProof4FHE.HasteBoots.WhirJointBatch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointWeights
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open WhirAuxLinear (trap combine combine_sub)
open WhirBooleanRows (dot)
open WhirLiftSource (Pairs Rep entry original)
open WhirLiftPhysical (folded Batch collision)
open WhirPulled (Lane lift clear)
open WhirJointSource (Values up Placement offset physical)
open WhirJointList (Domain Slot Agrees decoded slot)
open WhirJointBatch (Measured)
open WhirLiftBatch (Row)
open MatrixFold (Cube foldAll weight weightedEvaluation)
open Finset
open scoped Classical
noncomputable section

variable {d p h r n m b f t : ℕ}
def lane (xs : Pairs p) (fit : 2^xs.length * (4+p) ≤ 2^d) (l : Lane p) (i : ℕ) :=
  ∑ u : Cube xs.length, ∑ j : Lane p,
    if (offset fit u j).val = i then lift (weight xs u l j) else 0

theorem at_lane (xs : Pairs p) (fit : 2^xs.length * (4+p) ≤ 2^d) (l : Lane p)
    (v : ℕ → Goldilocks) :
    dot d (lift ∘ v) (lane xs fit l) =
      lift (foldAll xs (fun u j => v (offset fit u j).val) l) := by
  rw [MatrixFold.foldAll_eq_weightedEvaluation]
  simp only [dot,lane,mul_sum]
  rw [sum_comm]
  simp only [weightedEvaluation,Finset.sum_apply,Matrix.mulVec,dotProduct,map_sum,map_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (offset fit u j).val (mem_range.mpr (offset fit u j).isLt)]
  · simp [mul_comm]
  · intro i _ ne
    simp [Ne.symm ne]

abbrev Forms (h : ℕ) := Fin (h+1) → ℕ → K
def compress (a : Forms h) (gamma : K) := fun i => combine (fun j => a j i) gamma
def actual (d : ℕ) (a : Forms h) (v : ℕ → K) := fun j => dot d v (a j)

theorem linear (a : Forms h) (v : ℕ → K) (gamma : K) :
    dot d v (compress a gamma) = combine (actual d a v) gamma := by
  simp only [compress,actual,dot,combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-! One exceptional set per joint list entry. Every active row must
pass at the same challenge. -/
namespace Simultaneous
open WhirLedgerCandidates (anyTest sum_tests)
open WhirJointList (Word)

section
variable {F : Type} [Field F] (active : Fin r → Prop)
    (lhs rhs : Fin r → Fin (h+1) → F)

def missed (z : F) :=
  (∀ i, active i → combine (lhs i) z = combine (rhs i) z) ∧
    ∃ i, active i ∧ lhs i ≠ rhs i

theorem single [Fintype F] :
    (univ.filter (missed active lhs rhs)).card ≤ if r = 0 then 0 else h := by
  split
  · subst r
    simp [missed]
  apply WhirAuxLinear.witness_count
  rintro _ ⟨_,i,used,wrong⟩
  obtain ⟨j,ne⟩ := Function.ne_iff.mp wrong
  refine ⟨lhs i - rhs i,fun z hz => ⟨?_,j,sub_ne_zero.mpr ne⟩⟩
  simpa only [combine,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using hz.1 i used

end

variable (code : Domain b f (2^d+t)) (ys : Word r b f)
    (active : Fin r → Prop) (a : Forms h) (sent : Fin r → Fin (h+1) → K)

abbrev bad :=
  anyTest (fun l : Slot b f => missed active (fun i => actual d a (decoded d (slot code ys l) i)) sent)

theorem count :
    (univ.filter (bad code ys active a sent)).card ≤
      LiftWhirAndGkr.bjListSize b f * (if r = 0 then 0 else h) := by
  exact sum_tests (fun l : Slot b f =>
    missed active (fun i => actual d a (decoded d (slot code ys l) i)) sent)
    _ _ (Fintype.card_fin _) (fun _ => single _ _ _)

theorem separate {v : Values r} {tail : WhirJointList.Bundle r} {z : K}
    (deg : ∀ i, (tail i).natDegree < t ∨ tail i = 0)
    (agree : Agrees code ys (up v) tail)
    (equal : ∀ i, active i → dot d (up v i) (compress a z) = combine (sent i) z)
    (clean : ¬ bad code ys active a sent z) :
    ∀ i, active i → actual d a (up v i) = sent i := by
  obtain ⟨l,recov⟩ := WhirJointList.recovered code ys (up v) tail deg agree
  have eq : (fun i => actual d a (decoded d (slot code ys l) i)) =
      (fun i => actual d a (up v i)) := by
    funext i j
    exact sum_congr rfl fun k hk => congrArg (· * a j k) (recov i k (mem_range.mp hk))
  intro i hi
  by_contra ne
  apply clean
  refine ⟨l,?_⟩
  dsimp only
  rw [eq]
  refine ⟨?_,i,hi,ne⟩
  intro j hj
  exact (linear a (up v j) z).symm.trans (equal j hj)

end Simultaneous

variable (code : Domain b f (2^d+t)) (ys : WhirJointList.Word r b f)
    (a : Forms h) (sent : Fin r → Fin (h+1) → K)

def batch : Batch (LiftWhirAndGkr.bjListSize b f * r) h where
  actual i := actual d a (decoded d (slot code ys (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2)
  sent i := sent (finProdFinEquiv.symm i).2

theorem separate {v : Values r} {tail : WhirJointList.Bundle r}
    {gamma : K}
    (deg : ∀ i, (tail i).natDegree < t ∨ tail i = 0)
    (agree : Agrees code ys (up v) tail)
    (equal : ∀ i, dot d (up v i) (compress a gamma) = combine (sent i) gamma)
    (clean : ¬ collision (batch code ys a sent) gamma) :
    ∀ i, actual d a (up v i) = sent i := by
  obtain ⟨l,recov⟩ := WhirJointList.recovered code ys (up v) tail deg agree
  intro i
  have eq : actual d a (decoded d (slot code ys l) i) = actual d a (up v i) := by
    funext j
    exact sum_congr rfl fun k hk => congrArg (· * a j k) (recov i k (mem_range.mp hk))
  by_contra ne
  apply clean
  refine ⟨finProdFinEquiv (l,i),?_⟩
  simp only [batch,Equiv.symm_apply_apply,eq]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  refine ⟨?_,j,sub_ne_zero.mpr hj⟩
  rw [combine_sub,← linear,equal,sub_self]

theorem consistent {v : Values r} {tail : WhirJointList.Bundle r}
    {alpha : Fin 2 → K} {y : Fin r → Row n} {gamma : K}
    (deg : ∀ i, (tail i).natDegree < t ∨ tail i = 0)
    (agree : Agrees code ys (up v) tail)
    (valid : Measured d (compress a gamma) alpha y v tail)
    (claims : ∀ i, (y i).2.1 = combine (sent i) gamma)
    (clean : ¬ collision (batch code ys a sent) gamma) :
    ∀ i, actual d a (up v i) = sent i :=
  separate code ys a sent deg agree (fun i => (valid i).1.trans (claims i)) clean

open WhirSharedMachine (shared history)
open WhirLiftPhysical (tag)
open WhirDeltaParent (Parent Observed lookup child)
open WhirLiftCache (Groups words)
open WhirMerkleCache (cache)
open WhirCacheAgreement (oldAt)
open WhirJointBatch (main)
open WhirRowSearch (streamKey)
open WhirMultiProof (Cache)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStoppedCache (inspect inspect_replay safe)
open WhirParameters (goldExt4Size)

variable {g : ℕ} {S R : Type}

def cost (q g r h : ℕ) :=
  (WhirSeedOrder.risk q + WhirSeedOrder.risk q + WhirLiftFreeze.cost q g 19) +
    (q : ENNReal) * ((((LiftWhirAndGkr.bjListSize 19 1 * (if r = 0 then 0 else h) : ℕ)) : ENNReal) / goldExt4Size)

theorem protectAt (tag : Input) (step : S → OracleMachine.Command S R) (start : S) (pr : Digest) (q index : ℕ)
    (groups : Parent → Groups g r) (forms : Parent → Input → Cache → Forms h)
    (claims : Parent → Input → Cache → Fin r → Fin (h+1) → K) :
    ∃ exc : Set World, law exc ≤ cost q g r h ∧
      ∀ u ∉ exc, ∀ p : Parent, p.early.length = index → Observed pr p u step start q →
      ∀ pre post gamma, (child pr p u).input <+: pre →
      WhirGamma.completed pr tag pre post gamma (shared u) (history step q start u).2 →
      let old := oldAt step start q pr tag pre u
      ¬ Simultaneous.bad main (words (groups p) 19 1 (cache step start q u))
          (fun _ => True) (forms p pre old) (claims p pre old) gamma := by
  let test := fun pre old =>
    let p := lookup pr index old pre
    Simultaneous.bad main (words (groups p) 19 1 old) (fun _ => True) (forms p pre old) (claims p pre old)
  obtain ⟨x,sx,hx⟩ := WhirSeedOrder.order step start q (WhirDeltaParent.read pr)
  obtain ⟨y,sy,hy⟩ := WhirLiftFreeze.freeze step start q pr groups index 19 1
  obtain ⟨z,sz,hz⟩ := WhirGamma.trials step start pr q tag
    (fun _ pre => inspect step start q (streamKey pr tag pre))
    (fun _ _ => inspect_replay _ _ _ _) (fun _ _ _ => safe _ _ _ _ _) test
    (LiftWhirAndGkr.bjListSize 19 1 * (if r = 0 then 0 else h)) (fun _ _ => Simultaneous.count _ _ _ _ _)
  refine ⟨(x ∪ y) ∪ z,(measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add sx sy)) sz),?_⟩
  intro u out p len obs pre post gamma pref done old
  have parent := WhirGkrMemory.bind_parent step start q pr tag p u
    (hx u (fun e => out (.inl (.inl e)))) obs pref done
  rw [len] at parent
  have eq := hy u (fun e => out (.inl (.inr e))) p len obs tag pre pref
  have good := hz u (fun e => out (.inr e)) pre gamma
    (WhirGamma.completed_observed step start pr q done) old ⟨0,fun _ _ => rfl⟩
  change lookup pr index old pre = p at parent
  simp only [test,parent] at good
  rw [← eq]
  exact good

theorem protect (step : S → OracleMachine.Command S R) (start : S) (pr : Digest) (q index : ℕ)
    (groups : Parent → Groups g r) (forms : Parent → Input → Cache → Forms h)
    (claims : Parent → Input → Cache → Fin r → Fin (h+1) → K) :
    ∃ exc : Set World, law exc ≤ cost q g r h ∧
      ∀ u ∉ exc, ∀ p : Parent, p.early.length = index → Observed pr p u step start q →
      ∀ pre post gamma, (child pr p u).input <+: pre →
      WhirGamma.completed pr tag pre post gamma (shared u) (history step q start u).2 →
      let old := oldAt step start q pr tag pre u
      ¬ Simultaneous.bad main (words (groups p) 19 1 (cache step start q u))
          (fun _ => True) (forms p pre old) (claims p pre old) gamma :=
  protectAt tag step start pr q index groups forms claims

open WhirGkrBooks (Located schema Schema)
open WhirJointSource (Layout Fits)
open WhirLiftPhysical (tables)
open WhirGkrTree (Identity)
open WhirJointBatch (source)
open WhirGamma (completed chain firstTag secondTag)
open WhirRowSearch (multiLabel)
open WhirAgreement (mix)

variable {s : WhirLookupRegistration.Setup} {index l : ℕ}
    {c : WhirGkrLayout.Chain s n l} {data : WhirGkrTerminal.Data s}
    {z : WhirLiftSource.Lift c data} {mem aux : WhirOtp.Memory}
    {comm : WhirCacheAgreement.Commitments}

def Covers (pos : Placement c data z r 18) (mem : WhirOtp.Memory)
    (forms : Forms h) (claims : Fin r → Fin (h+1) → K) :=
  ∀ i : Rep data, ∀ j : Fin (z.count i), ∀ k : Lane data.shape.extra,
    ∃ e, forms e = lane ((original c data).toList.take z.depth) pos.fits k ∧
      claims (pos.row i j) e = lift (clear (entry (z.rows i) j) mem k)

theorem verify (step : S → OracleMachine.Command S R) (start : S) (pr : Digest) (q L m : ℕ)
    (groups : Parent → Groups g r) (forms : Parent → Input → Cache → Forms h)
    (claims : Parent → Input → Cache → Fin r → Fin (h+1) → K)
    (w : Input → ℕ → K) (alpha : Input → Fin 2 → K)
    (init : Input → Row (2^20)) (rows : Input → ℕ → Row (2^20)) :
    ∃ exc : Set World, law exc ≤ cost q g r h + (q : ENNReal) * (1 / 2^183) ∧
    ∀ u ∉ exc, ∀ (desc : Parent → Schema s) (layout : Parent → Layout s r 18),
    WhirLiftFreeze.Result (source desc layout groups)
      pr step start q index u comm c data z mem aux →
    ∃ p first final, Located pr step start q index u comm c p first final ∧
      ∀ pos : Placement c data z r 18, desc p = schema data → Fits c data z pos (layout p) →
      ∀ gp gn gamma, (child pr p u).input <+: gp →
      completed pr tag gp gn gamma (shared u) (history step q start u).2 →
      let old := oldAt step start q pr tag gp u
      let A := forms p gp old
      let B := claims p gp old
      Covers pos mem A B →
      ∀ (pre last suffix next post : Input) (t : Fin m → K) (x y : K),
      pre.length = L → w pre = compress A gamma →
      chain pr multiLabel (shared u) (history step q start u).2 last m pre t →
      completed pr firstTag (last ++ suffix) next x (shared u) (history step q start u).2 →
      completed pr secondTag next post y (shared u) (history step q start u).2 →
      let v := fun i : Fin m => rows pre i.val
      WhirLiftBatch.inner 18 228 main.cert.A main.xs (w pre) (alpha pre) (init pre + mix v t) x y →
      ∀ Y : Fin r → Row (2^20), (∀ i, Y i = init pre ∨ ∃ e, Y i = v e) →
      (∀ i, (Y i).1 = words (groups p) 19 1 (cache step start q u) i) →
      (∀ i, (Y i).2.1 = combine (B i) gamma) →
      ∃ vals tails, Measured 18 (w pre) (alpha pre) Y vals tails ∧
        Identity c data (tables c data z (physical c data z pos vals)) mem aux := by
  obtain ⟨x,sx,hx⟩ := protect step start pr q index groups forms claims
  obtain ⟨y,sy,hy⟩ := WhirJointBatch.main_sound step start pr L q m w alpha init rows
  refine ⟨x ∪ y,(measure_union_le _ _).trans
    (add_le_add sx (sy.trans (WhirLiftBatch.numeric q (by decide)))),?_⟩
  intro u out desc layout result
  obtain ⟨p,fst,final,loc,good⟩ := result
  refine ⟨p,fst,final,loc,?_⟩
  intro pos hs hl gp gn gamma pref done old A B cov pre last suffix next post t x y len weights
    runs one two v innerOk Y members link sent
  have clean := hx u (fun e => out (.inl e)) p loc.1 loc.2.2.1 gp gn gamma pref done
  have joint := hy u (fun e => out (.inr e)) pre last suffix next post t x y len runs one two innerOk
  obtain ⟨vals,tails,deg,agree,valid⟩ :=
    WhirJointBatch.extract main (groups p) _ (fun _ => ⟨_,rfl⟩) joint Y members link
  refine ⟨vals,tails,valid,?_⟩
  rw [weights] at valid
  have ok := Simultaneous.separate main _ (fun _ => True) A B deg agree
    (fun i _ => (valid i).1.trans (sent i)) clean
  by_contra bad
  obtain ⟨i,j,k,ne⟩ := good pos vals tails hs hl deg agree bad
  obtain ⟨e,ha,hb⟩ := cov i j k
  have eq := congrFun (ok (pos.row i j) trivial) e
  rw [actual,ha,hb] at eq
  apply ne
  apply lift.injective
  exact (at_lane _ pos.fits k (vals (pos.row i j))).symm.trans eq

theorem numeric (q g r h : ℕ) (hq : q ≤ 2^128) (hg : g ≤ 2^64) (hr : r = 0 ∨ h ≤ 2^64) :
    cost q g r h + (q : ENNReal) * (1 / 2^183) ≤ (q : ENNReal) * (1 / 2^155) := by
  have seed : WhirSeedOrder.risk q + WhirSeedOrder.risk q ≤ WhirForkCache.budget q := le_self_add
  have cap : LiftWhirAndGkr.bjListSize 19 1 * (if r = 0 then 0 else h) ≤ 2^100 := by
    by_cases empty : r = 0
    · simp [empty]
    rw [ite_eq_right empty]
    exact (Nat.mul_le_mul_left _ (hr.resolve_left empty)).trans (by decide +kernel)
  have cast : ((LiftWhirAndGkr.bjListSize 19 1 * (if r = 0 then 0 else h) : ℕ) : ENNReal) ≤ 2^100 :=
    by exact_mod_cast cap
  unfold cost
  refine (add_le_add (add_le_add
    (add_le_add (seed.trans (WhirForkCache.numeric q hq)) (WhirLiftFreeze.group_bound q g hg hq))
    (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right cast _) bot_le)) le_rfl).trans ?_
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have nz : (goldExt4Size : ENNReal) ≠ 0 := by exact_mod_cast (by decide +kernel : goldExt4Size ≠ 0)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast]
  norm_num [goldExt4Size,WhirParameters.goldilocksPrime]

end
end FormalProof4FHE.HasteBoots.WhirJointWeights
