module
public import FormalProof4FHE.HasteBoots.WhirLedgerCandidates

@[expose] public section
/-! Retain the first auxiliary interpolation bound before rounding to a power of two. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTightPairs
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirLedgerCandidates (sum_tests anyPair)
open WhirJointPairs (close pairs project separate decode)
open WhirBetaCandidates (Table)
open WhirEtaCounting (initial)
open WhirAgreement (Graph)
open WhirIncidence (atZ)
open WhirCounting WhirInterpolation WhirClassicalRounds Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev limit : ℕ := 3295721216

private theorem certificate :
    (2^17-(2^15-1))*(degrees (2^15-1) initial.J initial.Z initial.B initial.B).1 +
      (initial.J-initial.B)*(initial.A-(2^15-1)) < (limit+1)*(initial.A-(2^15-1)) := by
  decide +kernel

private theorem rawBound {F : Type} [Field F] {a β k : ℕ} {agr : ℚ} (cert : Certificate (2^(a+β)) k agr)
    (xs ys : Fin (2^(a+β)) → F) (distinct : Function.Injective xs)
    (char : ∀ i : ℕ, 0 < i → i ≤ cert.B → (i : F) ≠ 0)
    (geom : RegularBound cert xs ys)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k cert.A xs ys p) :
    s.card * (cert.A-(k-1)) ≤
      (2^(a+β)-(k-1))*(degrees (k-1) cert.J cert.Z cert.B cert.B).1 +
      (cert.J-cert.B)*(cert.A-(k-1)) := by
  classical
  obtain ⟨c,nz,vanish⟩ := fixed_interpolant cert.valid cert.degree cert.positive xs ys distinct
  obtain ⟨ne,degree,weight⟩ := bounds c nz
  let d := (jet c).natDegree
  let parts := fun i => s.filter (Regular (jet c) i)
  let tail := s.filter fun p => (jet c).leadingCoeff.eval p = 0
  have cover : s ⊆ ((range d).biUnion parts) ∪ tail := by
    intro p hp
    obtain ⟨deg,t,sz,agree⟩ := close p hp
    have root : plug (jet c) p = 0 := by rw [bridge]; exact vanish p deg t sz agree
    rcases stage _ _ root (fun i hi le => char i hi (le.trans degree)) with h | ⟨i,hi,h⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,h⟩⟩)
  have tailSize : tail.card ≤ cert.J-d := (tailCount _ ne s).trans (weight d)
  have size := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add card_biUnion_le tailSize))
  refine (Nat.mul_le_mul_right _ size).trans ?_
  have h := (numeric cert).1
  have hk := cert.degree
  refine combine (by omega) h.2.2.2.1 h.2.1 (fun i => (parts i).card) d degree ?_
  intro i hi
  apply geom c nz i hi
  intro p hp
  exact ⟨close p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

private theorem listBound (xs ys : Fin (2^17) → K) (distinct : Function.Injective xs)
    (s : Finset K[X]) (ok : ∀ p ∈ s, Close (2^15) initial.A xs ys p) :
    s.card ≤ limit := by
  let cert : Certificate (2^17) (2^15) (LiftWhirAndGkr.round7AgreementUpper 2) := by exact initial
  have geom := regular_of_geometry cert xs ys distinct
    (WhirTaylor.gold_geometry cert (by unfold WhirTaylor.small; decide +kernel))
  have char (i : ℕ) (hi : 0 < i) (le : i ≤ cert.B) : (i : K) ≠ 0 := by
    intro zero
    exact Nat.not_dvd_of_pos_of_lt hi
      (le.trans_lt (show cert.B < NativeFields.goldilocksModulus by decide +kernel))
      ((CharP.cast_eq_zero_iff K NativeFields.goldilocksModulus i).mp zero)
  have bound := rawBound (a := 17) (β := 0) (k := 2^15)
    (agr := LiftWhirAndGkr.round7AgreementUpper 2) cert xs ys distinct char geom s ok
  by_contra! big
  exact (Nat.not_le_of_gt certificate) ((Nat.mul_le_mul_right _ big).trans bound)

variable (j : Fin 4)

theorem bound (t : Table) (s : Finset (Graph K)) (ok : ∀ r ∈ s, close j t r) :
    s.card ≤ limit := by
  by_contra! h
  obtain ⟨u,sub,len⟩ := exists_subset_card_eq h
  have small : u.card^2 < Fintype.card K := by
    rw [len,WhirGoldFour.card]
    exact lt_of_lt_of_le (by decide +kernel) WhirParameters.goldExt4Size_ge_pow255
  obtain ⟨z,inj⟩ := separate u small
  have cap : (u.image (fun r => atZ r z)).card ≤ limit := by
    apply listBound t.xs (t.words 0 + z • t.words j) t.distinct
    intro p hp
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact project j t r (ok r (sub hr)) z
  rw [card_image_of_injOn inj,len] at cap
  omega

theorem size (t : Table) : (pairs j t).card ≤ limit :=
  bound j t _ fun _ h => (WhirJointPairs.finite j t).mem_toFinset.mp h

theorem pair_count (j : Fin 4) (t : Table) (test : Memory → Memory → K → Prop) (k : ℕ)
    (small : ∀ a c, (univ.filter (test a c)).card ≤ k) :
    (univ.filter (anyPair j t test)).card ≤ limit * k := by
  refine (sum_tests (fun r : ↥(pairs j t) => test (decode r.val.1) (decode r.val.2))
    k (pairs j t).card (Fintype.card_coe _) (fun r => small _ _)).trans ?_
  exact Nat.mul_le_mul_right k (size j t)

end
end FormalProof4FHE.HasteBoots.WhirHonestTightPairs
