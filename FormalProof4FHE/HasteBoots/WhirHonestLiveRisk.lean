module
public import FormalProof4FHE.HasteBoots.WhirHonestLiveCheck

@[expose] public section
/-! Charge only selected configurations that can complete, with an explicit residual for omitted runs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLiveRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost)
open WhirHonestNonceScope (Guarded)
open WhirHonestViewOptions (essential)
open WhirHonestViewScan (view guarded exactView)
open WhirHonestViewRank (decode)
open WhirHonestViewRisk (failure)
open WhirHonestLiveCheck (live check reached)
open WhirHonestLiveMenu (menu width peak below)
open WhirHonestWideOpening (price)
open WhirHonestWidePrice (limit)
open scoped Classical
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {Y : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (p : Program (Selection br ks index n m k))
    (probe : Program Y)

def missed (keep : Y → Finset (Selection br ks index n m k)) : Set World :=
  {w | w ∈ live pow18 pr ctx b p ∧ answer p w ∉ keep (answer probe w)}

theorem partialBound (guard : Guarded probe) (hq : q ≤ 2^128)
    (room : ∀ w, cost probe w + b ≤ q) (M : ℕ)
    (keep : Y → Finset (Selection br ks index n m k))
    (size : ∀ w, (keep (answer probe w)).card ≤ M) :
    law {w | failure pow18 pr ctx b p w} ≤
      (M : ENNReal) * price pow18 q b n + law (missed pow18 pr ctx b p probe keep) := by
  have risk := WhirHonestClaimBudget.family pow18 pr ctx q b
    (fun _ : Fin M => probe) (fun i y => decode p i.val (keep y)) (fun _ => guard) hq
  rw [Fintype.card_fin] at risk
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add risk le_rfl))
  intro w hit
  obtain ⟨ok,short⟩ := reached pow18 pr ctx b p w hit
  let t := keep (answer probe w)
  by_cases mem : answer p w ∈ t
  · left
    let a : t := ⟨answer p w,mem⟩
    let j := t.equivFin a
    have eq : decode p j.val t = answer p w := by
      rw [decode,dite_eq_left j.isLt]
      exact congrArg Subtype.val (t.equivFin.symm_apply_apply a)
    refine ⟨⟨j.val,j.isLt.trans_le (size w)⟩,?_⟩
    dsimp only
    unfold t at eq
    rw [eq]
    exact ⟨(Nat.add_le_add_left short _).trans (room w),hit⟩
  · exact .inr ⟨ok,mem⟩

theorem full (guard : Guarded probe) (hq : q ≤ 2^128) (room : ∀ w, cost probe w + b ≤ q) :
    law {w | failure pow18 pr ctx b p w} ≤
      (peak p (live pow18 pr ctx b p) probe : ENNReal) * price pow18 q b n := by
  let s := live pow18 pr ctx b p
  have empty : missed pow18 pr ctx b p probe (menu p s probe) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨ok,no⟩
    exact no ((WhirHonestLiveMenu.possibleAt p s probe _ _).mpr ⟨w,ok,rfl,rfl⟩)
  have h := partialBound pow18 pr ctx q b p probe guard hq room _
    (menu p s probe) (below p s probe)
  rw [empty,measure_empty,add_zero] at h
  exact h

theorem automatic {Z : Type} (source : Program Z) (hq : (essential source).card + b ≤ 2^128) :
    law {w | failure pow18 pr ctx b p w} ≤
      (peak p (live pow18 pr ctx b p) (view source) : ENNReal) *
        price pow18 ((essential source).card + b) b n :=
  full pow18 pr ctx _ b p (view source) (guarded source) hq
    (fun w => Nat.add_le_add_right (exactView source w).2 _)

theorem bits {Z : Type} (source : Program Z) (d : ℕ) (hd : d ≤ 81)
    (hn : b * n ≤ 2^140) (room : (essential source).card + b ≤ limit)
    (few : peak p (live pow18 pr ctx b p) (view source) ≤ 2^d) :
    law {w | failure pow18 pr ctx b p w} ≤ 1 / 2^(81-d) := by
  refine (full pow18 pr ctx limit b p (view source) (guarded source)
    WhirHonestWidePrice.range.2 (fun w => (Nat.add_le_add_right
      (exactView source w).2 _).trans room)).trans ?_
  refine (mul_le_mul' (Nat.cast_le.mpr few) ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 b n hn))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,Nat.add_sub_of_le hd,one_mul]

theorem unique (hn : b * n ≤ 2^140)
    (room : (essential (check pow18 pr ctx b p)).card + b ≤ limit)
    (same : ∀ w ∈ live pow18 pr ctx b p, ∀ v ∈ live pow18 pr ctx b p,
      WhirHonestViewOptions.agree w v → answer p w = answer p v) :
    law {w | failure pow18 pr ctx b p w} ≤ 1 / 2^81 := by
  let c := check pow18 pr ctx b p
  let s := live pow18 pr ctx b p
  apply bits pow18 pr ctx b p c 0 (by decide) hn room
  rw [pow_zero]
  apply WhirHonestLiveMenu.peak_le
  intro w
  apply Finset.card_le_one.mpr
  have eq := WhirHonestLiveMenu.compatible p s c (WhirHonestLiveCheck.exactCheck pow18 pr ctx b p) w
  intro a ha u hu
  obtain ⟨v,hv,av,rfl⟩ := (eq a).mp ha
  obtain ⟨z,hz,az,rfl⟩ := (eq u).mp hu
  exact same v hv z hz (fun x hx i => (av x hx i).symm.trans (az x hx i))

end
end FormalProof4FHE.HasteBoots.WhirHonestLiveRisk
