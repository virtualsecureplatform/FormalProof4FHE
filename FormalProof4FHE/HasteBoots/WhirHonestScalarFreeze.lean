module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarCut

@[expose] public section
/-! Freeze cache targets selected from both the collector output and the scalar prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarFreeze
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirPreludeCases (tape)
open WhirRowSearch (streamKey)
open WhirSharedMachine (seen first first_observation)
open WhirMerkleCache (keys cut)
open WhirScalarRoots (Reads price)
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


variable {X Y A : Type} (p : Program X) (f : X → Program Y)

variable (q : ℕ) (pr : Digest) (tag : Input) {n : ℕ}

theorem freeze (root : X → Input → Digest) (b : ℕ) (small : b ≤ 15) :
    ∃ exc : Set World, law exc ≤ risk q ∧
      ∀ u ∉ exc, ∀ pre post z, streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history step q (OracleProgram.bind p f) u).2 →
        Matches (oldAt step (OracleProgram.bind p f) q pr tag pre u) (cache step (OracleProgram.bind p f) q u) (root (answer p u) pre) b := by
  let select := WhirRowReplay.select pr tag (@step Y)
  let bad (j : Fin q) := {u | ¬ Safe (cache step (OracleProgram.bind p f) j u) (cache step (OracleProgram.bind p f) q u)
    (root (answer p (tape (history step j (OracleProgram.bind p f) u).2)) (select (history step j (OracleProgram.bind p f) u))) b}
  have each (j : Fin q) : law (bad j) ≤
      (q : ENNReal) * ((max q (2^16) : ℕ) / (2 : ENNReal)^512) := by
    let pick := fun (h : (Program Y ⊕ Y) × List Observation) old => targets old (root (answer p (tape h.2)) (select h)) b
    have cap (u) : (WhirMerkleCache.chosen step (OracleProgram.bind p f) j pick u).card ≤ 2^16 :=
      (WhirMultiProof.target_bound _ _ b).trans ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ small)))
    refine (measure_mono ?_).trans ((WhirMerkleCache.bound step (OracleProgram.bind p f) j pick q _ j.isLt.le cap).trans ?_)
    · exact fun u h => Classical.byContradiction fun no => h ⟨fun c => no (.inl c),fun a => no (.inr a)⟩
    · gcongr
      exact j.isLt.le
  refine ⟨⋃ j, bad j,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun j _ => each j
  intro u out pre post z fresh done ctx round k hk
  obtain ⟨j,hp,replay,eq⟩ := WhirHonestScalarCut.atCut p f q pr tag pre u fresh
    (WhirGamma.completed_observed step (OracleProgram.bind p f) pr q done).1
  have safe : Safe (cache step (OracleProgram.bind p f) j u) (cache step (OracleProgram.bind p f) q u)
      (root (answer p (tape (history step j (OracleProgram.bind p f) u).2)) (select (history step j (OracleProgram.bind p f) u))) b :=
    Classical.byContradiction fun h => out (Set.mem_iUnion.mpr ⟨j,h⟩)
  unfold select at safe
  rw [hp,replay] at safe
  rw [eq,← WhirShortCache.read _ _ _ _ _ _ hk]
  exact WhirProbeCache.match_of_safe step (OracleProgram.bind p f) q j.castSucc u _ _ safe ctx round k hk

theorem fixed (read : X → Cache → Input → A) (limited : ∀ x pre, Reads n (fun c => read x c pre)) :
    ∃ exc : Set World, law exc ≤ price q n ∧
      ∀ u ∉ exc, ∀ pre post z, streamKey pr tag pre ∉ keys (path p u) →
        completed pr tag pre post z (shared u) (history step q (OracleProgram.bind p f) u).2 →
        read (answer p u) (oldAt step (OracleProgram.bind p f) q pr tag pre u) pre = read (answer p u) (cache step (OracleProgram.bind p f) q u) pre := by
  choose root ok using limited
  choose bad sz safe using fun (i : Fin n) (b : Fin 16) =>
    freeze p f q pr tag (fun x pre => root x pre i) b.val (by omega)
  refine ⟨⋃ i, ⋃ b, bad i b,(measure_iUnion_fintype_le law _).trans ?_,?_⟩
  · have each (i) : law (⋃ b, bad i b) ≤ 16 * risk q := by
      refine (measure_iUnion_fintype_le law _).trans ?_
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s := univ) fun b _ => sz i b
    simpa only [price,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun i _ => each i
  intro u out pre post z fresh done
  apply ok (answer p u) pre
  intro i b hb
  exact safe i ⟨b,by omega⟩ u
    (fun h => out (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨_,h⟩⟩)) pre post z fresh done

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarFreeze
