module
public import FormalProof4FHE.HasteBoots.WhirWireRecovery
public import FormalProof4FHE.HasteBoots.WhirFoldAnswers

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirWireBounds
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Passed split returned)
open WhirProofProgram (tree level verify ensure ensured rejected prepare base Base)
open WhirMultiProof (Entry Group group)
open WhirGroupSlots (Info Table Row put fill)
open WhirCacheAgreement (Commitments)
open WhirProofRounds (Opening authenticate)
open WhirWireRecovery (ExtFits Fits)
noncomputable section

theorem group_size {xs : List Entry} {aux rest : List Digest} {gs : List Group}
    (ok : group xs aux = some (gs,rest)) :
    gs.length ≤ xs.length ∧ aux.length ≤ xs.length + rest.length := by
  induction xs,aux using group.induct generalizing gs rest with
  | case1 => simp [group] at ok; simp [← ok.1,← ok.2]
  | case2 => simp [group] at ok
  | case3 x s ss =>
    simp [group] at ok
    simp [← ok.1,← ok.2]
  | case4 x y xs aux pair ih =>
    rw [group.eq_def] at ok
    obtain ⟨⟨tail,left⟩,run⟩ := Option.ne_none_iff_exists'.mp (show group xs aux ≠ none by
      intro h
      simp [pair,h] at ok)
    simp [pair,run] at ok
    rw [← ok.1,← ok.2]
    have h := ih run
    simp only [List.length_cons]
    omega
  | case5 x y xs ne => simp [group,ne] at ok
  | case6 x y xs ne s ss ih =>
    rw [group,ite_eq_right ne,Option.map_eq_some_iff] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := ok
    cases eq
    have h := ih run
    simp only [List.length_cons] at h ⊢
    omega

variable {w : World} {log : List Observation}

theorem level_size {l : ℕ} {gs : List Group} {xs : List Entry}
    (ok : Passed w log (level l gs) xs) : xs.length = gs.length := by
  induction gs generalizing xs with
  | nil =>
    rw [level] at ok
    rw [← returned ok]
    rfl
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    rw [level] at ok
    obtain ⟨_,_,tail⟩ := split ok
    obtain ⟨ys,hy,ret⟩ := split tail
    rw [← returned ret,List.length_cons,List.length_cons,ih hy]

theorem tree_size {root : Digest} {depth l : ℕ} {xs : List Entry} {aux : List Digest}
    (ok : Passed w log (tree root depth l xs aux) ()) :
    aux.length ≤ depth * xs.length := by
  induction depth generalizing xs aux l with
  | zero =>
    rw [tree] at ok
    simp [(ensured w ok).1.1]
  | succ depth ih =>
    rw [tree] at ok
    split at ok
    next => exact (rejected w ok).elim
    next gs rest hg =>
      obtain ⟨ys,hl,hr⟩ := split ok
      have ⟨small,cost⟩ := group_size hg
      rw [Nat.succ_mul,add_comm]
      exact cost.trans (Nat.add_le_add_left ((ih hr).trans
        (Nat.mul_le_mul_left _ ((level_size hl).le.trans small))) _)

theorem sizes {A : Type} {encode : ℕ → A → Input} {opened : ℕ → A} {root : Digest}
    {depth : ℕ} {js : List ℕ} {aux : List Digest}
    (ok : Passed w log (verify encode opened root depth js aux) ()) :
    js.length < 2^64 ∧ aux.length < 2^64 := by
  obtain ⟨ds,_,rest⟩ := split ok
  obtain ⟨⟨depthOk,_,_,order,range⟩,checked⟩ := ensured w rest
  have nd : js.Nodup := order.imp (fun h => Nat.ne_of_lt h)
  have bound : js.length ≤ (List.range (2^depth)).length :=
    nd.length_le_of_subset (fun x hx => List.mem_range.mpr (range x hx))
  rw [List.length_range] at bound
  have le := bound.trans (Nat.pow_le_pow_right (by decide) depthOk)
  have cost := tree_size checked
  rw [List.length_zip] at cost
  exact ⟨by omega,cost.trans_lt ((Nat.mul_le_mul depthOk
    ((min_le_left _ _).trans le)).trans_lt (by decide))⟩

theorem extension {ctx root : Digest} {round b k : ℕ} {js : List ℕ} {op : Opening k}
    (ok : Passed w log (authenticate ctx root round b js op) ()) : ExtFits op := by
  obtain ⟨size,pass⟩ := ensured w ok
  have h := sizes pass
  exact ⟨size.trans_lt h.1,h.2⟩

theorem keys (d : Info) (xs : List Row) (t out : Table) (ok : fill d t xs = some out) :
    out.keys.length ≤ t.keys.length + xs.length := by
  induction xs generalizing t with
  | nil =>
    simp [fill] at ok
    simp [ok]
  | cons x xs ih =>
    rw [fill] at ok
    split at ok
    next =>
      have h := ih _ ok
      have le : (put d t x).keys.length ≤ t.keys.length + 1 := by
        simp only [put]; split <;> simp
      simp only [List.length_cons]
      omega
    next => contradiction

theorem prepared {d : Info} {c : Commitments} {n : ℕ} {t : Table}
    (ok : Passed w log (prepare d c n) t) : n = t.keys.length ∧ n ≤ 4 := by
  unfold prepare at ok
  cases h : fill d WhirGroupSlots.empty (List.ofFn id) with
  | none =>
    rw [h] at ok
    exact (rejected w ok).elim
  | some table =>
    rw [h] at ok
    obtain ⟨⟨_,size⟩,rest⟩ := ensured w ok
    obtain ⟨_,_,ret⟩ := split rest
    obtain rfl := returned ret
    refine ⟨size,?_⟩
    rw [size]
    simpa [WhirGroupSlots.empty,Row] using keys _ _ _ _ h

theorem base_size {d : Info} {c : Commitments} {b : Base} {t : Table}
    {root : Digest} {js : List ℕ}
    (setup : Passed w log (prepare d c b.paths.length) t)
    (ok : Passed w log (base d c root t js b) ()) :
    (∀ i, (b.rows i).length < 2^64) ∧ b.masks.length < 2^64 ∧ b.paths.length < 2^64 ∧
      (∀ l ∈ b.paths, l.length < 2^64) ∧ b.maskPath.length < 2^64 := by
  obtain ⟨equal,le⟩ := prepared setup
  obtain ⟨rows,rest⟩ := ensured w ok
  obtain ⟨_,each,mask⟩ := split rest
  obtain ⟨count,check⟩ := ensured w mask
  obtain ⟨bound,path⟩ := sizes check
  refine ⟨fun i => (rows i).trans_lt bound,count.trans_lt bound,by omega,?_,path⟩
  intro l hl
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  let j : Fin t.keys.length := ⟨i,by omega⟩
  have size := (sizes (WhirProofProgram.each_ok w each j (List.mem_finRange _))).2
  change (b.paths[i]?.getD []).length < 2^64 at size
  rwa [hi,Option.getD_some] at size

open WhirGoldFour (K)
open WhirSharedPath (Instance)
open WhirProofLoop (Proof)
open WhirForkVerifier (Wire)
open WhirContinuation (program check)
open WhirOodBinding (Auxiliary)
open WhirBatchBridge (Data)
open WhirFoldAnswers (opened)
open WhirWireRecovery (read extract)
open WhirProofBytes (codec)

variable {S R : Type} {q g fuel : ℕ} {aux : Auxiliary S R q g}
    {inst : Instance} {data : Data} {beta eta : K} {pre : Input} {tab : Table}

theorem accepted {p : Proof}
    (setup : Passed w log (prepare inst.groups inst.commitments p.firstPath.paths.length) tab)
    (ok : Passed w log (check aux fuel inst data beta eta pre p tab) ()) : Fits p := by
  obtain ⟨_,prog,_⟩ := split ok
  obtain ⟨_,hx,rest⟩ := split prog
  obtain ⟨_,hy,rest⟩ := split rest
  obtain ⟨_,hz,rest⟩ := split rest
  obtain ⟨_,_,rest⟩ := split rest
  obtain ⟨_,last,_⟩ := split rest
  obtain ⟨_,_,tail⟩ := split last
  obtain ⟨_,final,_⟩ := split tail
  obtain ⟨rows,mask,paths,siblings,maskPath⟩ :=
    base_size setup (opened _ _ _ hx).1
  exact ⟨rows,mask,paths,siblings,maskPath,
    extension (opened _ _ _ hy).1,extension (opened _ _ _ hz).1,extension final⟩

/-- Successful verification determines a unique canonical byte string,
including all auxiliary hashes. No external vector bounds are needed. -/
theorem representable {k : ℕ} (v : Wire k)
    (setup : Passed w log (prepare inst.groups inst.commitments v.proof.firstPath.paths.length) tab)
    (ok : Passed w log (check aux fuel inst data beta eta pre v.proof tab) ()) :
    ∃! bytes, read v bytes = some v := by
  have h := accepted setup ok
  exact ⟨codec.encode (extract v h),WhirWireRecovery.roundtrip v h,
    fun _ hit => WhirWireRecovery.unique hit (WhirWireRecovery.roundtrip v h)⟩

open WhirForkVerifier (pipeline stage)
open WhirSharedMachine (history)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirForkExecution (Check)
open WhirProofBytes (install)
open OracleProgramMachine (step)

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (before : Check (Parent × Wire k)) (fuel : ℕ)

def after (aux : Auxiliary S R q g) (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k) :=
  let d := stage pub a p o.batch o.lin o.fold
  check aux fuel (WhirForkVerifier.inst pub a p d o.beta) d o.beta o.eta o.post p.proof o.table

/-- The other wire fields belong to the outer protocol. The PCS
segment has one canonical encoding on every accepted execution,
irrespective of any placeholder PCS fields used by the caller. -/
theorem machine (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k)
    (done : (history step q (pipeline pr pub before fuel (after pub fuel aux)) w).1 =
      .inr (some (a,p,o))) :
    ∃! bytes, ∀ template : Wire k, read template bytes =
      some { p with mult := template.mult, gates := template.gates, cross := template.cross, flags := template.flags } := by
  obtain ⟨_,mid,tail⟩ :=
    WhirForkVerifier.segment pr pub q before fuel (after pub fuel aux) w a p o done
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p step _ q mid
  have h := accepted acc.prepared tail
  refine ⟨codec.encode (extract p h),?_,?_⟩
  · intro template
    rw [WhirWireRecovery.read,NativeExactCodec.read_encode,Option.map_some]
    exact congrArg (fun v : Wire k => some { v with mult := template.mult, gates := template.gates, cross := template.cross, flags := template.flags })
      (WhirWireRecovery.recover p h)
  · exact fun _ hit => WhirWireRecovery.unique (hit p) (WhirWireRecovery.roundtrip p h)

end
end FormalProof4FHE.HasteBoots.WhirWireBounds
