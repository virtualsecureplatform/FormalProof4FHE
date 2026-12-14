module
public import FormalProof4FHE.HasteBoots.WhirProbeSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirScalarRoots
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Safe targets extWord)
open WhirMerkleCache (cache)
open WhirProbeCache (Matches)
open WhirSharedMachine (history shared)
open WhirCacheAgreement (oldAt risk)
open WhirGamma (completed)
open scoped Classical
noncomputable section

variable {n m : ℕ} {A B : Type}

/-- Only the requested extension words must agree. The choice of roots
can depend on the input prefix but cannot depend on a scalar response. -/
def Reads (n : ℕ) (f : Cache → A) :=
  ∃ root : Fin n → Digest, ∀ old final : Cache,
    (∀ j b, b ≤ 15 → Matches old final (root j) b) → f old = f final

theorem constant (x : A) : Reads 0 (fun _ => x) :=
  ⟨Fin.elim0,fun _ _ _ => rfl⟩

theorem word (ctx : Digest) (round : ℕ) (root : Digest) {b k : ℕ} (hb : b ≤ 15) (hk : k ≤ 4) :
    Reads 1 (fun c => extWord ctx round c root b k) :=
  ⟨fun _ => root,fun _ _ h => h 0 b hb ctx round k hk⟩

theorem transform {f : Cache → A} (h : Reads n f) (g : A → B) :
    Reads n (fun c => g (f c)) := by
  obtain ⟨root,ok⟩ := h
  exact ⟨root,fun _ _ agree => congrArg g (ok _ _ agree)⟩

theorem pair {f : Cache → A} {g : Cache → B} (h : Reads n f) (k : Reads m g) :
    Reads (n+m) (fun c => (f c,g c)) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr⟩ := k
  refine ⟨Fin.append l r,fun a b yes => Prod.ext (hl a b ?_) (hr a b ?_)⟩
  · intro i
    simpa only [Fin.append_left] using yes (i.castAdd m)
  · intro i
    simpa only [Fin.append_right] using yes (Fin.natAdd n i)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (pr : Digest) (tag : Input)

theorem freeze (root : Input → Digest) (b : ℕ) (small : b ≤ 15) :
    ∃ exc : Set World, law exc ≤ risk q ∧
      ∀ u ∉ exc, ∀ pre post z, completed pr tag pre post z (shared u) (history step q start u).2 →
        Matches (oldAt step start q pr tag pre u) (cache step start q u) (root pre) b := by
  let select := WhirRowReplay.select pr tag step
  let bad (j : Fin q) := {u | ¬ Safe (cache step start j u) (cache step start q u)
    (root (select (history step j start u))) b}
  have each (j : Fin q) : law (bad j) ≤
      (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
    let pick := fun h old => targets old (root (select h)) b
    have cap (u) : (WhirMerkleCache.chosen step start j pick u).card ≤ 2^16 :=
      (WhirMultiProof.target_bound _ _ b).trans ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ small)))
    refine (measure_mono ?_).trans ((WhirMerkleCache.bound step start j pick q _ j.isLt.le cap).trans ?_)
    · exact fun u h => Classical.byContradiction fun no => h ⟨fun c => no (.inl c),fun a => no (.inr a)⟩
    · gcongr
      exact j.isLt.le
  refine ⟨⋃ j, bad j,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j _ => each j
  intro u out pre post z done ctx round k hk
  obtain ⟨j,hp,eq⟩ := WhirCacheAgreement.probe_prefix step start q pr tag pre u
    (WhirGamma.completed_observed step start pr q done).1
  have safe : Safe (cache step start j u) (cache step start q u)
      (root (select (history step j start u))) b :=
    Classical.byContradiction fun h => out (Set.mem_iUnion.mpr ⟨j,h⟩)
  unfold select at safe
  rw [hp] at safe
  rw [eq,← WhirShortCache.read _ _ _ _ _ _ hk]
  exact WhirProbeCache.match_of_safe step start q j.castSucc u _ _ safe ctx round k hk

def price (q n : ℕ) := (n : ENNReal) * (16 * risk q)

theorem fixed (f : Cache → Input → A) (limited : ∀ pre, Reads n (fun c => f c pre)) :
    ∃ exc : Set World, law exc ≤ price q n ∧
      ∀ u ∉ exc, ∀ pre post z, completed pr tag pre post z (shared u) (history step q start u).2 →
        f (oldAt step start q pr tag pre u) pre = f (cache step start q u) pre := by
  choose root ok using limited
  choose bad sz safe using fun (i : Fin n) (b : Fin 16) =>
    freeze step start q pr tag (fun pre => root pre i) b.val (by omega)
  refine ⟨⋃ i, ⋃ b, bad i b,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · have each (i) : law (⋃ b, bad i b) ≤ 16 * risk q := by
      refine (measure_iUnion_fintype_le law _).trans ?_
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s := univ) fun b _ => sz i b
    simpa only [price,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => each i
  intro u out pre post z done
  apply ok pre
  intro i b hb
  exact safe i ⟨b,by omega⟩ u
    (fun h => out (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨_,h⟩⟩)) pre post z done

open WhirPriorScalars (Request View Ready rate scan scan_replay scan_safe)
open WhirGoldFour (K)
open WhirRowSearch (streamKey)
open ObservationReplay

variable (r : Cache → ℕ) (plan : (c : Cache) → Fin (r c) → Request)
    (read : (c : Cache) → Input → View (r c) → A)

def value (c : Cache) (pre : Input) (u : World) :=
  read c pre (WhirTotalView.view pr pre (plan c) u)

def inspect (f : ℕ) (pre : Input) (u : World) : Execution A := do
  let c ← WhirStoppedCache.inspect step start q (streamKey pr tag pre) u
  let v ← scan pr f pre (plan c) u
  return read c pre v

/-- A cache-dependent scalar reader is charged at the first exposure of
the scalar stream. The plan and even the number of prior requests may vary. -/
theorem charge (limited : ∀ pre, Reads n (fun c => value pr r plan read c pre))
    (test : Input → A → K → Prop) (E : ℕ)
    (small : ∀ pre a, (univ.filter (test pre a)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ price q n + rate q E ∧
      ∀ u ∉ exc, ∀ pre post z, completed pr tag pre post z (shared u) (history step q start u).2 →
        let c := cache step start q u
        ∀ v, Ready pr pre (plan c) u v → ¬ test pre (read c pre v) z := by
  have rp (f pre) : Replayable (inspect step start q pr tag r plan read f pre) := by
    apply bind_replay (WhirStoppedCache.inspect_replay step start q _)
    intro c
    exact bind_replay (scan_replay pr f pre _) (fun _ => pure_replay _)
  have free (f pre u) : CausalStreamExposure.seen
      (inspect step start q pr tag r plan read f pre u).run.2 (streamKey pr tag pre) = false := by
    simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure,List.append_nil]
    rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],WhirStoppedCache.safe,scan_safe,Bool.false_or]
  obtain ⟨e,se,he⟩ := fixed step start q pr tag (value pr r plan read) limited
  obtain ⟨f,sf,hf⟩ := WhirGamma.trials step start pr q tag _ rp free test E small
  refine ⟨WhirTotalView.bad ∪ (e ∪ f),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    exact (measure_union_le _ _).trans (add_le_add se sf)
  intro u out pre post z done c v ready
  let old := oldAt step start q pr tag pre u
  have eq := congrFun (he u (fun h => out (.inr (.inl h))) pre post z done) u
  change value pr r plan read old pre u = read c pre (WhirTotalView.view pr pre (plan c) u) at eq
  rw [WhirMainInitial.recovered pr ready] at eq
  rw [← eq]
  apply hf u (fun h => out (.inr (.inr h))) pre z (WhirGamma.completed_observed step start pr q done)
  obtain ⟨N,hN⟩ := WhirPriorScalars.stable pr pre (plan old) u _
    (WhirTotalView.ready pr pre (plan old) u (fun h => out (.inl h)))
  refine ⟨N,fun a ha => ?_⟩
  simp only [inspect,ObservationReplay.run_bind,CanonicalTranscriptSampler.run_pure]
  change read old pre (scan pr a pre (plan old) u).run.1 = _
  rw [hN a ha]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirScalarRoots
