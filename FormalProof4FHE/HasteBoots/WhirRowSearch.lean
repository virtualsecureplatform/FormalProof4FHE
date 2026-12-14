module
public import FormalProof4FHE.HasteBoots.WhirDomain
public import FormalProof4FHE.HasteBoots.WhirSharedMachine

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRowSearch
open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries WhirGoldFour
open WhirSharedMachine WhirParameters OracleHistoryCharge ObservationReplay
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open TypedFieldRequest (scalarValue scalarPhase)
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

def singleLabel := utf8 "LiftWHIR row fold r"
def multiLabel := utf8 "LiftWHIR multi-root row fold r"

def source (profile : Digest) (tag pre : Input) :=
  scalarPhase goldilocksModulus 4 7 ⟨pre,profile⟩ tag

def streamKey (profile : Digest) (tag pre : Input) := (source profile tag pre).pending.input

theorem injective (profile : Digest) (tag : Input) : Function.Injective (streamKey profile tag) := by
  intro x y h
  unfold streamKey source scalarPhase beginField NativeExtensionRequest.prepare
    TypedFieldRequest.prepare appendBytes absorb at h
  simp only [WriterT.run_mk] at h
  exact List.append_cancel_right (List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right h)))

def sampled (profile : Digest) (tag pre : Input) (u : World) (z : K) :=
  ∃ fuel st tr, (OracleProgram.run (TypedFieldRequest.extension goldilocksModulus 4 7 fuel
    ⟨pre,profile⟩ .scalar tag 1) u).run.1 = .finished st tr ∧ z = scalarValue basis st.values

theorem sampled_values {profile : Digest} {tag pre : Input} {u : World} {z : K}
    (hit : sampled profile tag pre (shared u) z) :
    ∃ fuel, values fuel 1 (source profile tag pre) u = some (fun _ => z) := by
  obtain ⟨fuel,st,tr,done,rfl⟩ := hit
  refine ⟨fuel,?_⟩
  rw [← values_shared]
  have eq := NativeFieldVectorLaw.finished_values goldilocksModulus fuel 4
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,profile⟩ .scalar) 4 7)
    tag (shared u) st tr done
  unfold values source scalarPhase
  rw [eq, Option.map_some]
  congr 1
  funext j
  rw [Subsingleton.elim j 0]
  unfold CanonicalExtensionSampler.assemble scalarValue
  congr 1

variable {S A : Type} (step : S → Command S A) (s : S)
    (profile : Digest) (tag : Input) (bad : Input → K → Prop) (E : ℕ)
    (count : ∀ pre, (univ.filter (bad pre)).card ≤ E)

def hitAt (i : ℕ) : Set World := {u | ∃ pre z,
  first step (history step i s u) = some (streamKey profile tag pre) ∧
  sampled profile tag pre (shared u) z ∧ bad pre z}

include count in
theorem charge (i : ℕ) :
    law (hitAt step s profile tag bad i) ≤ (E : ENNReal) / goldExt4Size := by
  let past := OracleProgram.run (take (compile step) i (s,[]))
  have replay : Replayable past := OracleProgram.run_replay _
  let _inst := histories_countable replay
  let e := hitAt step s profile tag bad i
  let b := (E : ENNReal) / goldExt4Size
  have localBound (h : Histories past) : law (fiber past h ∩ e) ≤ law (fiber past h) * b := by
    obtain ⟨h,u,rfl⟩ := h
    let request := fun x => CausalStreamExposure.firstRead (compile step) (past x).run
    have sameFirst (x) : request x = first step (history step i s x) := by
      unfold request past
      rw [simulation,first_eq]
    by_cases found : ∃ pre, request u = some (streamKey profile tag pre)
    · obtain ⟨pre,sel⟩ := found
      have sub : fiber past ⟨(past u).run,u,rfl⟩ ∩ e ⊆ fiber past ⟨(past u).run,u,rfl⟩ ∩
          {x | ∃ fuel, (values fuel 1 (source profile tag pre) x).elim False (fun v => bad pre (v 0))} := by
        rintro x ⟨same,p,z,hp,hz,loss⟩
        refine ⟨same,?_⟩
        change (past x).run = (past u).run at same
        rw [← sameFirst] at hp
        unfold request at hp
        unfold request at sel
        rw [same,sel] at hp
        obtain rfl := injective profile tag (Option.some.inj hp)
        obtain ⟨fuel,hf⟩ := sampled_values hz
        exact ⟨fuel,by rw [hf]; exact loss⟩
      refine (measure_mono sub).trans ?_
      unfold fiber
      rw [← cond_mul_eq_inter (ObservationReplay.fiber_measurable replay u),mul_comm]
      exact mul_le_mul_of_nonneg_left (scalar (compile step) replay u (source profile tag pre)
        sel _ E (count pre)) bot_le
    · have empty : fiber past ⟨(past u).run,u,rfl⟩ ∩ e = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨same,p,z,hp,_⟩
        change (past x).run = (past u).run at same
        rw [← sameFirst] at hp
        unfold request at hp
        rw [same] at hp
        exact found ⟨p,hp⟩
      rw [empty,measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber past h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber past h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber past h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint past)
                    (OracleHistoryCharge.fiber_measurable replay), fibers_cover, measure_univ, one_mul]

include count in
theorem search (q : ℕ) :
    law {u | ∃ pre z, seen step (streamKey profile tag pre) q s u = true ∧
      sampled profile tag pre (shared u) z ∧ bad pre z} ≤
      (q : ENNReal) * ((E : ENNReal) / goldExt4Size) := by
  let events := fun i : Fin q => hitAt step s profile tag bad i
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le law events).trans ?_)
  · rintro u ⟨pre,z,seenKey,hz,h⟩
    obtain ⟨i,hi⟩ := first_observation step _ q s u seenKey
    exact Set.mem_iUnion.mpr ⟨i,pre,z,hi,hz,h⟩
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin q => fun _ => charge step s profile tag bad E count i)

open WhirAgreement
variable {W I : Type} [AddCommGroup W] [Module K W]

/-- The accumulator and direction must be determined by the typed prefix.
The adversary may have queried any of the corresponding inputs early. -/
def Run (q : ℕ) (data : Input → W × W) (u : World) :
    (m : ℕ) → W → (Fin m → W) → (Fin m → K) → Prop
  | 0, _, _, _ => True
  | m+1, a, rows, t =>
    (∃ pre, data pre = (a,rows 0) ∧ seen step (streamKey profile tag pre) q s u = true ∧
      sampled profile tag pre (shared u) (t 0)) ∧
    Run q data u m (a + t 0 • rows 0) (Fin.tail rows) (Fin.tail t)

theorem locate (q : ℕ) (data : Input → W × W) (u : World)
    (C : I → Submodule K W) (m : ℕ) (a : W) (rows : Fin m → W) (t : Fin m → K)
    (run : Run step s profile tag q data u m a rows t) (loss : rowBad C a rows t) :
    ∃ pre z, seen step (streamKey profile tag pre) q s u = true ∧
      sampled profile tag pre (shared u) z ∧ fails C (data pre).1 (data pre).2 z := by
  induction m generalizing a with
  | zero =>
    obtain ⟨i,hit,miss⟩ := loss
    simp [mix] at hit
    simp [hit] at miss
  | succ m ih =>
    rw [Run] at run
    obtain ⟨⟨pre,eq,seenKey,hz⟩,rest⟩ := run
    obtain ⟨i,hit,miss⟩ := loss
    have combine : a + mix rows t = (a + t 0 • rows 0) + mix (Fin.tail rows) (Fin.tail t) := by
      simp only [mix,LinearMap.coe_mk,AddHom.coe_mk]
      rw [Fin.sum_univ_succ,← add_assoc]
      rfl
    rw [combine] at hit
    by_cases tail : ∀ j, Fin.tail rows j ∈ C i
    · have acc := (C i).sub_mem hit (combination (C i) (Fin.tail rows) (Fin.tail t) tail)
      rw [add_sub_cancel_right] at acc
      refine ⟨pre,t 0,seenKey,hz,?_⟩
      rw [eq]
      refine ⟨i,acc,?_⟩
      intro head
      rcases miss with ha|⟨j,hj⟩
      · apply ha
        simpa only [add_sub_cancel_right] using (C i).sub_mem acc ((C i).smul_mem (t 0) head)
      · apply hj
        exact Fin.cases head tail j
    · push Not at tail
      exact ih _ _ _ rest ⟨i,hit,Or.inr tail⟩

theorem rows_search (q : ℕ) (data : Input → W × W) (C : I → Submodule K W)
    (line : Line C E) :
    law {u | ∃ m a rows t, Run step s profile tag q data u m a rows t ∧ rowBad C a rows t} ≤
      (q : ENNReal) * ((E : ENNReal) / goldExt4Size) := by
  refine (measure_mono ?_).trans (search step s profile tag
    (fun pre => fails C (data pre).1 (data pre).2) E (fun _ => line _ _) q)
  rintro u ⟨m,a,rows,t,run,loss⟩
  exact locate step s profile tag q data u C m a rows t run loss

open WhirClassicalRounds Polynomial
open NativeFields (Goldilocks)

def draw (pre : Input) (fuel : ℕ) (u : World) :=
  (OracleProgram.run (TypedFieldRequest.extension goldilocksModulus 4 7 fuel
    ⟨pre,profile⟩ .scalar tag 1) u).run

theorem read (pre : Input) (fuel : ℕ) (u : World) (st : NativeFieldVector.State) (tr : Transcript)
    (done : (draw profile tag pre fuel u).1 = .finished st tr) :
    (draw profile tag pre fuel u).2.any (exposed (streamKey profile tag pre)) = true := by
  let ph := source profile tag pre
  let init := NativeFieldVector.initial ph 4
  have eq : draw profile tag pre fuel u =
      let d := NativeFieldVector.driveExecute goldilocksModulus fuel init u
      (d.1,.start ph.pending.input :: d.2) := by
    unfold draw
    rw [← TypedFieldRequest.drive_scalar,OracleProgram.run_bind,ObservationReplay.run_bind,
      TypedFieldRequest.run_beginScalar,NativeFieldVector.run_drive]
    rfl
  rw [eq] at done ⊢
  cases fuel with
  | zero =>
    simp [NativeFieldVector.driveExecute,NativeFieldVector.execute,NativeFieldVector.finishExecute,
      init,NativeFieldVector.initial] at done
  | succ n =>
    have head := TypedFieldRequest.drive_read_head goldilocksModulus u init (by change (4 : ℕ) ≠ 0; decide)
    rw [Nat.add_comm n 1,NativeFieldVector.drive_add]
    simp only [List.any_cons, exposed, Bool.false_or,List.any_append,Bool.or_eq_true]
    left
    apply List.any_eq_true.mpr
    refine ⟨_,List.mem_of_mem_head? (by rw [head]; exact rfl),?_⟩
    simp only [exposed,bytes_length,decide_eq_true_eq]
    exact ⟨rfl,by decide +kernel⟩

/-- Requests are chained by the actual returned transcript, including
the receipt of every rejected coefficient. -/
def Chain (data : Input → W × W) (u : World) (log : List Observation) :
    (m : ℕ) → Input → W → (Fin m → W) → (Fin m → K) → Prop
  | 0, _, _, _, _ => True
  | m+1, pre, a, rows, t =>
    data pre = (a,rows 0) ∧ ∃ fuel st post,
      (draw profile tag pre fuel u).1 = .finished st ⟨post,profile⟩ ∧
      t 0 = scalarValue basis st.values ∧
      (∀ o ∈ (draw profile tag pre fuel u).2, o ∈ log) ∧
      Chain data u log m post (a + t 0 • rows 0) (Fin.tail rows) (Fin.tail t)

theorem chain_run (q : ℕ) (data : Input → W × W) (u : World)
    (m : ℕ) (pre : Input) (a : W) (rows : Fin m → W) (t : Fin m → K)
    (chain : Chain profile tag data (shared u) (history step q s u).2 m pre a rows t) :
    Run step s profile tag q data u m a rows t := by
  induction m generalizing pre a with
  | zero => trivial
  | succ m ih =>
    rw [Chain] at chain
    obtain ⟨eq,fuel,st,post,done,hz,logs,rest⟩ := chain
    rw [Run]
    refine ⟨⟨pre,eq,?_,fuel,st,_,done,hz⟩,ih _ _ _ _ rest⟩
    obtain ⟨o,mem,h⟩ := List.any_eq_true.mp (read profile tag pre fuel (shared u) st _ done)
    exact List.any_eq_true.mpr ⟨o,logs o mem,h⟩

/-- One exceptional event covers all row counts, words and candidate
polynomials consistent with the prefix data, including early probes. -/
theorem correlated (q : ℕ) {b k : ℕ} {agr : ℚ} (c : Certificate (2^b) k agr)
    (width : b ≤ 32) (ok : WhirOrdinary.Checked c)
    (w : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : w^(2^(b+shift-1)) = -1)
    (data : Input → (Fin (2^b) → K) × (Fin (2^b) → K)) :
    let xs := WhirDomain.points b w shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ m pre a rows t,
        Chain profile tag data (shared u) (history step q s u).2 m pre a rows t →
        ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (a + mix rows t) p).card →
          ∃ r : K[X], ∃ v : Fin m → K[X], r.natDegree < k ∧ (∀ j, (v j).natDegree < k) ∧
            p = r + mix v t ∧ ∀ i, i ∈ matchesAt xs (a + mix rows t) p ↔
              r.eval (xs i) = a i ∧ ∀ j, (v j).eval (xs i) = rows j i := by
  intro xs
  have distinct : Function.Injective xs := WhirDomain.checked (by omega) pos half
  have line := WhirOrdinary.gold_line c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  refine ⟨_,rows_search step s profile tag _ q data _ line,?_⟩
  intro u outside m pre a rows t chain p dp size
  have run := chain_run step s profile tag q data u m pre a rows t chain
  have good : ¬ rowBad (code xs (k-1) c.A) a rows t :=
    fun h => outside ⟨m,a,rows,t,run,h⟩
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  obtain ⟨r,v,dr,dv,e,h⟩ := affine_full xs a rows distinct (show k-1 < c.A by omega)
    t good p (by omega) size
  exact ⟨r,v,by omega,fun j => by have := dv j; omega,e,h⟩
end
end FormalProof4FHE.HasteBoots.WhirRowSearch
