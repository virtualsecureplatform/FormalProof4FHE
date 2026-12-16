module
public import FormalProof4FHE.HasteBoots.WhirHonestLiveTrace

@[expose] public section
/-! Minimize over retained configurations and replay budgets, charging omitted completions exactly. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLiveOptimum
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost)
open WhirHonestOuterRun (core)
open WhirHonestNonceScope (Guarded)
open WhirHonestViewOptions (essential)
open WhirHonestViewScan (view guarded exactView)
open WhirHonestViewRank (decode)
open WhirHonestViewRisk (failure)
open WhirHonestLiveCheck (live reached)
open WhirHonestLiveMenu (menu peak below)
open WhirHonestWideOpening (price)
open WhirHonestWidePrice (limit)
open WhirHonestLiveTrace (residual traces weight mass observe)
open WhirLogSelection (Trace record)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {Y : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (p : Program (Selection br ks index n m k))
    (probe : Program Y)

def choices : Set (ℕ × ℕ × Finset Trace) :=
  {z | z.1 ≤ 2^128 ∧ z.2.1 ≤ peak p (live pow18 pr ctx b p) probe ∧
    ∃ keep : Y → Finset (Selection br ks index n m k),
      (∀ w, (keep (answer probe w)).card ≤ z.2.1) ∧
      traces pow18 pr ctx z.1 b p probe keep = z.2.2}

def score (n : ℕ) (z : ℕ × ℕ × Finset Trace) :=
  (z.2.1 : ENNReal) * price pow18 z.1 b n + weight z.2.2

def best := sInf (score pow18 b n '' choices pow18 pr ctx b p probe)

private theorem box (a m : ℕ) (l : Finset Trace) :
    {z : ℕ × ℕ × Finset Trace | z.1 ≤ a ∧ z.2.1 ≤ m ∧ z.2.2 ⊆ l}.Finite := by
  apply (Finset.finite_toSet ((Finset.range (a + 1)) ×ˢ
    (Finset.range (m + 1) ×ˢ l.powerset))).subset
  rintro ⟨i,j,t⟩ ⟨hi,hj,sub⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_powerset.mpr sub⟩⟩

theorem attained :
    ∃ z ∈ choices pow18 pr ctx b p probe, best pow18 pr ctx b p probe = score pow18 b n z := by
  let l := logs (record (observe pow18 pr ctx b p probe))
  let m := peak p (live pow18 pr ctx b p) probe
  have finite : (choices pow18 pr ctx b p probe).Finite := by
    apply (box (2^128) m l).subset
    rintro z ⟨ha,hd,keep,_,eq⟩
    refine ⟨ha,hd,?_⟩
    rw [← eq]
    exact Finset.filter_subset _ _
  have nonempty : (choices pow18 pr ctx b p probe).Nonempty :=
    ⟨(0,0,traces pow18 pr ctx 0 b p probe (fun _ => ∅)),Nat.zero_le _,Nat.zero_le _,
      fun _ => ∅,fun _ => le_rfl,rfl⟩
  obtain ⟨z,hz,minimal⟩ := Set.exists_min_image _ (score pow18 b n) finite nonempty
  refine ⟨z,hz,le_antisymm (sInf_le (Set.mem_image_of_mem _ hz)) ?_⟩
  apply le_sInf
  rintro _ ⟨y,hy,rfl⟩
  exact minimal y hy

theorem risk (guard : Guarded probe) :
    law {w | failure pow18 pr ctx b p w} ≤ best pow18 pr ctx b p probe := by
  obtain ⟨⟨a,d,t⟩,⟨hq,_,keep,size,eq⟩,minEq⟩ := attained pow18 pr ctx b p probe
  change traces pow18 pr ctx a b p probe keep = t at eq
  rw [minEq,score]
  dsimp only
  rw [← eq,← mass]
  have bound := WhirHonestClaimBudget.family pow18 pr ctx a b
    (fun _ : Fin d => probe) (fun i y => decode p i.val (keep y)) (fun _ => guard) hq
  rw [Fintype.card_fin] at bound
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add bound le_rfl))
  intro w hit
  by_cases fits : cost probe w + cost (core pow18 pr ctx b (answer p w)) w ≤ a ∧
      answer p w ∈ keep (answer probe w)
  · left
    let u := keep (answer probe w)
    let x : u := ⟨answer p w,fits.2⟩
    let i := u.equivFin x
    have same : decode p i.val u = answer p w := by
      rw [decode,dite_eq_left i.isLt]
      exact congrArg Subtype.val (u.equivFin.symm_apply_apply x)
    refine ⟨⟨i.val,i.isLt.trans_le (size w)⟩,?_⟩
    dsimp only
    unfold u at same
    rw [same]
    exact ⟨fits.1,hit⟩
  · exact .inr ⟨(reached pow18 pr ctx b p w hit).1,fits⟩

theorem compare (hq : q ≤ 2^128) (M : ℕ) (hm : M ≤ peak p (live pow18 pr ctx b p) probe)
    (keep : Y → Finset (Selection br ks index n m k))
    (size : ∀ w, (keep (answer probe w)).card ≤ M) :
    best pow18 pr ctx b p probe ≤ (M : ENNReal) * price pow18 q b n +
      law (residual pow18 pr ctx q b p probe keep) := by
  rw [mass]
  exact sInf_le ⟨(q,M,traces pow18 pr ctx q b p probe keep),⟨hq,hm,keep,size,rfl⟩,rfl⟩

theorem full (hq : q ≤ 2^128) (room : ∀ w, cost probe w + b ≤ q) :
    best pow18 pr ctx b p probe ≤
      (peak p (live pow18 pr ctx b p) probe : ENNReal) * price pow18 q b n := by
  let s := live pow18 pr ctx b p
  have empty : residual pow18 pr ctx q b p probe (menu p s probe) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨ok,no⟩
    apply no
    refine ⟨?_,(WhirHonestLiveMenu.possibleAt p s probe _ _).mpr ⟨w,ok,rfl,rfl⟩⟩
    obtain ⟨a,r,o,done⟩ := ok
    exact (Nat.add_le_add_left ((WhirPrefixCongruence.done b _).mp done).1 _).trans (room w)
  have h := compare pow18 pr ctx q b p probe hq _ le_rfl (menu p s probe) (below p s probe)
  rw [empty,measure_empty,add_zero] at h
  exact h

theorem automatic :
    law {w | failure pow18 pr ctx b p w} ≤ best pow18 pr ctx b p (view p) :=
  risk pow18 pr ctx b p _ (guarded p)

theorem previous (hq : (essential p).card + b ≤ 2^128) :
    best pow18 pr ctx b p (view p) ≤
      (WhirHonestViewRank.peak p : ENNReal) *
        price pow18 ((essential p).card + b) b n :=
  (full pow18 pr ctx _ b p (view p) hq (fun w =>
    Nat.add_le_add_right (exactView p w).2 _)).trans
      (mul_le_mul' (Nat.cast_le.mpr (WhirHonestLiveMenu.noLarger p _)) le_rfl)

theorem anyPolicy (hq : q ≤ 2^128) (M : ℕ)
    (keep : Y → Finset (Selection br ks index n m k))
    (size : ∀ w, (keep (answer probe w)).card ≤ M) :
    best pow18 pr ctx b p probe ≤ (M : ENNReal) * price pow18 q b n +
      law (residual pow18 pr ctx q b p probe keep) := by
  let s := live pow18 pr ctx b p
  rcases le_total M (peak p s probe) with small|large
  · exact compare pow18 pr ctx q b p probe hq M small keep size
  refine (compare pow18 pr ctx q b p probe hq _ le_rfl
    (menu p s probe) (below p s probe)).trans ?_
  refine add_le_add (mul_le_mul' (Nat.cast_le.mpr large) le_rfl) (measure_mono ?_)
  rintro w ⟨ok,miss⟩
  exact ⟨ok,fun covered => miss ⟨covered.1,
    (WhirHonestLiveMenu.possibleAt p s probe _ _).mpr ⟨w,ok,rfl,rfl⟩⟩⟩

theorem cap : best pow18 pr ctx b p probe ≤ law (live pow18 pr ctx b p) := by
  have h := anyPolicy pow18 pr ctx 0 b p probe (Nat.zero_le _) 0 (fun _ => ∅) (fun _ => le_rfl)
  rw [Nat.cast_zero,zero_mul,zero_add] at h
  exact h.trans (measure_mono (fun _ h => h.1))

theorem rare (hn : b * n ≤ 2^140) (candidate : Y → Selection br ks index n m k)
    (small : weight (traces pow18 pr ctx limit b p probe (fun y => {candidate y})) ≤ 1 / 2^81) :
    best pow18 pr ctx b p probe ≤ 1 / 2^80 := by
  have h := anyPolicy pow18 pr ctx limit b p probe WhirHonestWidePrice.range.2 1
    (fun y => {candidate y}) (by simp)
  rw [Nat.cast_one,one_mul,mass] at h
  refine h.trans ((add_le_add ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 b n hn)) small).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestLiveOptimum
