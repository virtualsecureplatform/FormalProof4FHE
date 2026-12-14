module
public import FormalProof4FHE.HasteBoots.WhirPreludeAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeCases
open InputIndexedOracle NativeTranscript OracleProgram ObservationReplay
open NativeRootMessage (Digest)
open WhirSharedMachine (shared view)
open WhirLookupRegistration (Setup Prelude)
open WhirTerminalMachine (Job Link)
open WhirPreludeAudit (Returns original guarded)
open scoped Classical
noncomputable section

variable {A : Type}

def gather (n : ℕ) (f : (Fin n → Byte) → Finset (List Observation)) :=
  Finset.univ.biUnion f

theorem included {n : ℕ} (f : (Fin n → Byte) → Finset (List Observation)) (b : Fin n → Byte)
    {l : List Observation} (h : l ∈ f b) : l ∈ gather n f :=
  Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,h⟩

attribute [local irreducible] gather

/-- Candidate logs are obtained by structural recursion. This deliberately
includes inconsistent answers to repeated calls, filtered by replay below. -/
def candidates : Program A → Finset (List Observation)
  | .pure _ => {[]}
  | .start x p => (candidates p).image (List.cons (.start x))
  | .read x i n f => (Finset.univ : Finset (Fin n → Byte)).biUnion fun b =>
      (candidates (f (List.ofFn b))).image (List.cons (.output x i (List.ofFn b)))
  | .hash x f => gather 64 fun b =>
      (candidates (f b)).image (List.cons (.hash x (List.ofFn b)))

theorem includes (p : Program A) (u : World) : (run p u).run.2 ∈ candidates p := by
  induction p with
  | pure => exact Finset.mem_singleton_self _
  | start x p ih => exact Finset.mem_image.mpr ⟨_,ih,rfl⟩
  | read x i n f ih =>
    exact Finset.mem_biUnion.mpr ⟨block u x i n,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_,ih _,rfl⟩⟩
  | hash x f ih =>
    rw [candidates]
    exact included (n := 64) (fun b => (candidates (f b)).image
      (List.cons (.hash x (List.ofFn b)))) (sha512 u x)
      (Finset.mem_image.mpr ⟨_,ih (sha512 u x),rfl⟩)

/-- Hash entries have already been converted to byte observations. -/
def patch (o : Observation) (u : World) : World :=
  match o with
  | .output x i bs => fun c => match c with
    | .inl (y,j) =>
        if x = y ∧ i ≤ j ∧ j < i + bs.length then bs[j-i]?.getD 0 else u c
    | .inr _ => u c
  | _ => u

def tape (l : List Observation) := (l.map view).foldr patch (fun _ => 0)

theorem byte {u : World} {o : Observation} (h : Matches u (view o)) (v : World)
    (c : Coordinate) (hc : c ∈ coordinates (view o) ∨ v c = u c) :
    patch (view o) v c = u c := by
  have out (x : Input) (i : ℕ) (bs : Input) (m : Matches u (.output x i bs))
      (either : c ∈ coordinates (.output x i bs) ∨ v c = u c) :
      patch (.output x i bs) v c = u c := by
    change bytes u x i bs.length = bs at m
    by_cases mem : c ∈ coordinates (.output x i bs)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
      have lt := Finset.mem_range.mp hj
      have eq := congrArg (fun l : Input => l[j]?.getD 0) m
      simp [bytes,block,shake,lt] at eq
      simpa [patch,lt] using eq.symm
    have same := either.resolve_left mem
    rcases c with ⟨y,j⟩|c
    · have no : ¬(x = y ∧ i ≤ j ∧ j < i + bs.length) := by
        rintro ⟨rfl,lo,hi⟩
        exact mem (Finset.mem_image.mpr ⟨j-i,Finset.mem_range.mpr (by omega),by
          simp [Nat.add_sub_of_le lo]⟩)
      simpa only [patch,ite_eq_right no] using same
    · exact same
  cases o with
  | start x => exact hc.resolve_left (by simp [view,coordinates])
  | output x i bs => exact out x i bs h hc
  | hash x bs => exact out x 0 bs h hc

theorem filled {u : World} {l : List Observation} (h : Agrees u (l.map view)) :
    ∀ c ∈ footprint (l.map view), tape l c = u c := by
  induction l with
  | nil => simp [footprint]
  | cons o l ih =>
    intro c hc
    apply byte (o := o) (h _ (List.mem_cons_self ..))
    obtain ⟨z,hz,hit⟩ := Finset.mem_biUnion.mp hc
    rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with eq|mem
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _
        (Finset.mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr mem,hit⟩))

theorem truthful {u : World} {l : List Observation} (h : Agrees (shared u) l) :
    Agrees (shared (tape l)) l := by
  have mapped := WhirScalarEvidence.mapped l h
  have actual := agrees_of_same _ _ _ mapped (filled mapped)
  intro o ho
  have eq := actual _ (List.mem_map_of_mem ho)
  cases o with
  | start => trivial
  | output => exact eq
  | hash x d =>
    have raw := h _ ho
    change List.ofFn (block u x 0 64) = d at raw
    change bytes (tape l) x 0 d.length = d at eq
    rw [show d.length = 64 by rw [← raw,List.length_ofFn]] at eq
    exact eq

variable {br ks : Setup} {index k n m : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (mode : Prelude br ks index k) (job : WhirAuxFork.Parent → Job br ks n m k)

def logs (p : WhirForkExecution.Check A) :=
  (candidates p).filter fun l =>
    let r := (run p (shared (tape l))).run
    r.2 = l ∧ r.1.isSome = true

theorem success {p : WhirForkExecution.Check A} {w : World} {a : A}
    (h : Returns w p a) : (run p (shared w)).run.2 ∈ logs p := by
  refine Finset.mem_filter.mpr ⟨includes p _,?_⟩
  have eq := (run_replay p).replay (shared w) _ (truthful ((run_replay p).truthful (shared w)))
  dsimp only
  rw [eq,h]
  exact ⟨rfl,rfl⟩

theorem realized {p : WhirForkExecution.Check A} {l : List Observation} :
    l ∈ logs p ↔ ∃ w a, (run p (shared w)).run = (some a,l) := by
  constructor
  · intro h
    obtain ⟨eq,ok⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨tape l,a,Prod.ext ha eq⟩
  · rintro ⟨w,a,h⟩
    have mem := success (p := p) (w := w) (a := a) (congrArg Prod.fst h)
    rwa [h] at mem

/-- A finite certificate on the original successful logs. Arbitrary
program equality in the audit still uses classical logic. -/
def Certificate :=
  ∀ l ∈ logs (original pr fuel attempts mode),
    (run (guarded pr fuel attempts mode job) (shared (tape l))).run.1.isSome = true

theorem exact_link : Certificate pr fuel attempts mode job ↔ Link pr fuel attempts (WhirLookupRegistration.plain br ks mode) job := by
  rw [WhirPreludeAudit.link_iff]
  constructor
  · intro cert w a h
    let p := original pr fuel attempts mode
    let l := (run p (shared w)).run.2
    have eq := (run_replay p).replay (shared w) (shared (tape l))
      (truthful ((run_replay p).truthful (shared w)))
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (cert l (success h))
    have hc : Returns (tape l) p b := WhirPreludeAudit.reflects pr fuel attempts mode job hb
    have ha : Returns (tape l) p a := (congrArg Prod.fst eq).trans h
    obtain rfl := WhirPreludeAudit.unique ha hc
    have actual : WhirForkExecution.Passed (tape l) l p a :=
      ⟨ha,by rw [eq]⟩
    exact WhirPreludeAudit.stable pr fuel attempts mode job actual
      ((run_replay p).truthful (shared w)) hb
  · intro all l hl
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hl).2.2
    exact Option.isSome_iff_exists.mpr ⟨a,all (tape l) a ha⟩

end
end FormalProof4FHE.HasteBoots.WhirPreludeCases
