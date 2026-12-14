module
public import FormalProof4FHE.HasteBoots.WhirClaimWords

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSeedOrder
open WhirSharedMachine WhirMerkleCache WhirStoppedCache WhirMultiProof
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) (read : Input → Digest)

/-- Include the next key itself so that the bound also rules out self-reference. -/
def guesses (i : ℕ) (u : World) :=
  (range (i+1)).image fun j => read ((first step (history step j start u)).getD [])

def risk (q : ℕ) : ENNReal := (q : ENNReal) * (q / (2 : ENNReal)^512)

theorem prediction :
    law (⋃ i : Fin q, hit step start i (guesses step start read i)) ≤ risk q := by
  refine (measure_iUnion_fintype_le law _).trans ?_
  have each (i : Fin q) : law (hit step start i (guesses step start read i)) ≤
      (q : ENNReal) / 2^512 := by
    apply WhirMerkleCache.charge
    · intro u
      exact card_image_le.trans ((card_range _).le.trans i.isLt)
    · intro u v eq
      apply image_congr
      intro j hj
      dsimp only
      rw [(stable step start (Nat.le_of_lt_succ (mem_range.mp hj)) u v eq).1]
  simpa only [risk,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => each i)

def recover (c : Cache) (seed : Digest) : Input :=
  if h : ∃ x, c x = some seed then h.choose else []

theorem unique {c : Cache} (safe : ¬ Collision c) {x : Input} {seed : Digest}
    (hx : c x = some seed) : recover c seed = x := by
  have h : ∃ y, c y = some seed := ⟨x,hx⟩
  rw [recover,dite_eq_left h]
  exact Classical.byContradiction fun ne => safe ⟨_,_,_,ne,h.choose_spec,hx⟩

def Ordered (u : World) :=
  ∀ (key parent : Input), seen step key q start u = true →
    cache step start q u parent = some (read key) →
    let old := frozenCache step start q key u
    old parent = some (read key) ∧ recover old (read key) = parent

theorem order :
    ∃ exc : Set World, law exc ≤ risk q + risk q ∧ ∀ u ∉ exc, Ordered step start q read u := by
  let bad := ⋃ i : Fin q, hit step start i (guesses step start read i)
  let clash := {u | Collision (cache step start q u)}
  have boundC : law clash ≤ risk q := by
    have h := WhirMerkleCache.bound step start q (fun _ _ => ∅) q q le_rfl
      (fun _ => Nat.zero_le q)
    rw [max_self] at h
    exact (measure_mono (fun _ h => Or.inl h)).trans h
  refine ⟨bad ∪ clash,(measure_union_le _ _).trans
    (add_le_add (prediction step start q read) boundC),?_⟩
  intro u out key parent exposed hp old
  have safe : ¬ Collision (cache step start q u) := fun h => out (.inr h)
  rw [cache_eq] at hp
  obtain ⟨j,unseen,after,request⟩ := onset step start q u parent hp.1
  let i := before step start q key u
  have atCut : first step (history step i start u) = some key := by
    obtain ⟨k,_,_,hk⟩ := onset step start q u key exposed
    have atFirst (stop : ℕ → ((S ⊕ R) × List Observation) → Prop)
        (atK : stop k (history step k start u)) :
        stop (cut step start stop q u) (history step (cut step start stop q u) start u) := by
      have le : cut step start stop q u ≤ k.val := Nat.find_min' (exists_cut step start stop q u) (.inr atK)
      exact (Nat.find_spec (exists_cut step start stop q u)).resolve_left (ne_of_lt (le.trans_lt k.isLt))
    exact atFirst (fun _ h => first step h = some key) hk
  have lt : j.val < i := by
    by_contra! le
    apply out
    left
    apply Set.mem_iUnion.mpr
    refine ⟨j,parent,unseen,request,mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le le),?_⟩⟩
    rw [atCut,Option.getD_some,hp.2]
  have held : old parent = some (read key) :=
    (cache_eq _ _ _ _ _ _).mpr ⟨prefix_seen step start lt u parent after,hp.2⟩
  refine ⟨held,unique ?_ held⟩
  rintro ⟨x,y,d,ne,hx,hy⟩
  have ext : WhirCacheAgreement.Extends old (cache step start q u) :=
    WhirCacheAgreement.extends_final step start q key u
  exact safe ⟨x,y,d,ne,ext _ _ hx,ext _ _ hy⟩

end
end FormalProof4FHE.HasteBoots.WhirSeedOrder
