module
public import FormalProof4FHE.HasteBoots.WhirRowReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRowClaims

open WhirGoldFour (K)
open WhirAgreement WhirClassicalRounds WhirOrdinary WhirRowReplay
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

section
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {n k A D : ℕ} {agr : ℚ}


/-- Membership simultaneously certifies agreement and every claimed
linear measurement of the same polynomial. -/
def checked (xs : (Fin n → F)) (D A : ℕ) (T : F[X] →ₗ[F] V) (s : Positions n A) :
    Submodule F ((Fin n → F) × V) where
  carrier := {y | ∃ p : F[X], p.natDegree ≤ D ∧ T p = y.2 ∧ ∀ i ∈ s.val, p.eval (xs i) = y.1 i}
  zero_mem' := ⟨0,by simp,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,ep,sp⟩ ⟨q,hq,eq,sq⟩
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),by rw [map_add,ep,eq]; rfl,?_⟩
    intro i hi
    rw [eval_add,sp i hi,sq i hi]
    rfl
  smul_mem' := by
    rintro z y ⟨p,hp,ep,sp⟩
    refine ⟨z • p,(natDegree_smul_le _ _).trans hp,by rw [map_smul,ep]; rfl,?_⟩
    intro i hi
    rw [eval_smul,sp i hi]
    rfl

variable [Fintype F]

def cancel (T : F[X] →ₗ[F] V) (a b : V) (r : Graph F) :=
  univ.filter fun z : F => T (r.1 + C z * r.2) = a + z • b ∧ T r.2 ≠ b

theorem cancel_one (T : F[X] →ₗ[F] V) (a b : V) (r : Graph F) :
    (cancel T a b r).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  unfold cancel at hx hy
  rw [mem_filter] at hx hy
  have ex := hx.2.1
  have ne := hx.2.2
  have ey := hy.2.1
  rw [← smul_eq_C_mul,map_add,map_smul] at ex ey
  have h : (x-y) • (T r.2 - b) = 0 := by
    rw [smul_sub,sub_smul,sub_smul,sub_eq_zero]
    simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) ex ey
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne))

theorem of_extra (xs : Fin n → F) (T : F[X] →ₗ[F] V) (E : ℕ)
    (full : ∀ (a b : V) (f g : Fin n → F), ∃ exc : Finset F, exc.card ≤ E ∧
      ∀ z ∉ exc, ∀ p : F[X], p.natDegree ≤ D → A ≤ (matchesAt xs (f + z • g) p).card →
        refined xs f g D (cancel T a b) (z,p)) :
    Line (checked xs D A T) E := by
  intro f g
  obtain ⟨exc,sz,good⟩ := full f.2 g.2 f.1 g.1
  refine (card_le_card ?_).trans sz
  intro z hz
  change z ∈ univ.filter (fails (checked xs D A T) f g) at hz
  rw [mem_filter] at hz
  obtain ⟨s,⟨p,dp,claim,agree⟩,bad⟩ := hz.2
  have sub : s.val ⊆ matchesAt xs (f.1 + z • g.1) p :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,agree i hi⟩
  by_contra out
  obtain ⟨u,v,_,dv,eq,exactSet,free⟩ := good z out p dp (s.property.trans (card_le_card sub))
  dsimp only at exactSet eq free
  rw [exactSet] at sub
  refine bad ⟨v,dv,?_,fun i hi => (mem_filter.mp (mem_inter.mp (sub hi)).2).2⟩
  by_contra ne
  apply free
  rw [eq] at claim
  rw [cancel,mem_filter]
  exact ⟨mem_univ _,claim,ne⟩


end

variable {V : Type} [AddCommGroup V] [Module K V] {n k A D : ℕ} {agr : ℚ}
abbrev Word (n : ℕ) := Fin n → K

theorem line (c : Certificate n k agr) (xs : Word n) (distinct : Function.Injective xs)
    (ok : Checked c) (T : K[X] →ₗ[K] V) :
    Line (checked xs (k-1) c.A T) (n^2*2^32-1) := by
  apply of_extra
  intro a b f g
  obtain ⟨exc,sz,good⟩ := gold_extra (cancel T a b) (cancel_one T a b)
    c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 f g
  exact ⟨exc,by omega,good⟩

variable {m : ℕ}

theorem transfer (xs : Word n) (distinct : Function.Injective xs)
    (hk : 1 < k) (threshold : k-1 < A) (T : K[X] →ₗ[K] V)
    (a : Word n × V) (rows : Fin m → Word n × V) (t : Fin m → K)
    (good : ¬ rowBad (checked xs (k-1) A T) a rows t)
    (p : K[X]) (dp : p.natDegree < k)
    (size : A ≤ (matchesAt xs (a + mix rows t).1 p).card)
    (claim : T p = (a + mix rows t).2) :
    ∃ b : K[X], ∃ r : Fin m → K[X], b.natDegree < k ∧ T b = a.2 ∧
      (∀ j, (r j).natDegree < k ∧ T (r j) = (rows j).2) ∧ p = b + mix r t ∧
      ∀ i, i ∈ matchesAt xs (a + mix rows t).1 p ↔
        b.eval (xs i) = a.1 i ∧ ∀ j, (r j).eval (xs i) = (rows j).1 i := by
  let s : Positions n A := ⟨_,size⟩
  have hit : a + mix rows t ∈ checked xs (k-1) A T s :=
    ⟨p,by omega,claim,fun _ hi => (mem_filter.mp hi).2⟩
  have base : a ∈ checked xs (k-1) A T s := by
    by_contra h
    exact good ⟨s,hit,Or.inl h⟩
  obtain ⟨b,db,cb,sb⟩ := base
  have each (j : Fin m) : ∃ v : K[X], v.natDegree ≤ k-1 ∧ T v = (rows j).2 ∧
      ∀ i ∈ s.val, v.eval (xs i) = (rows j).1 i := by
    change rows j ∈ checked xs (k-1) A T s
    by_contra h
    exact good ⟨s,hit,Or.inr ⟨j,h⟩⟩
  choose r dr cr sr using each
  have degree : (b + mix r t).natDegree ≤ k-1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le db (natDegree_sum_le_of_forall_le univ (fun j => t j • r j) fun j _ => (natDegree_smul_le _ _).trans (dr j))
  have eval (i : Fin n) (hb : b.eval (xs i) = a.1 i) (hr : ∀ j, (r j).eval (xs i) = (rows j).1 i) :
      (b + mix r t).eval (xs i) = (a + mix rows t).1 i := by
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,eval_add,hb,eval_finsetSum,eval_smul,hr,
      Prod.fst_add,Prod.fst_sum,Prod.smul_fst,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  have eq := identified xs _ distinct p (b + mix r t) (by omega) degree (threshold.trans_le size)
    (fun i hi => eval i (sb i hi) (fun j => sr j i hi))
  refine ⟨b,r,by omega,cb,fun j => ⟨by have := dr j; omega,cr j⟩,eq,fun i =>
    ⟨fun hi => ⟨sb i hi,fun j => sr j i hi⟩,?_⟩⟩
  rintro ⟨hb,hr⟩
  exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact eval i hb hr⟩

open InputIndexedOracle WhirParameters WhirSharedMachine
open NativeRootMessage (Digest)
open NativeFields (Goldilocks)

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (tag : Input) (L q : ℕ)

theorem correlated {b : ℕ} (c : Certificate (2^b) k agr)
    (width : b ≤ 32) (ok : Checked c)
    (w : Goldilocks) (shift : ℕ) (pos : 0 < b+shift) (half : w^(2^(b+shift-1)) = -1)
    (T : Input → K[X] →ₗ[K] V) (init : Input → Word (2^b) × V)
    (rows : Input → ℕ → Word (2^b) × V) :
    let xs := WhirDomain.points b w shift
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * ((((2^b)^2*2^32-1 : ℕ) : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ m (pre : Input) t, pre.length = L →
        Draws profile tag (shared u) (history step q start u).2 m pre t →
        let v := fun j : Fin m => rows pre j.val
        let folded := init pre + mix v t
        ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs folded.1 p).card → T pre p = folded.2 →
          ∃ a : K[X], ∃ r : Fin m → K[X], a.natDegree < k ∧ T pre a = (init pre).2 ∧
            (∀ j, (r j).natDegree < k ∧ T pre (r j) = (v j).2) ∧ p = a + mix r t ∧
            ∀ i, i ∈ matchesAt xs folded.1 p ↔
              a.eval (xs i) = (init pre).1 i ∧ ∀ j, (r j).eval (xs i) = (v j).1 i := by
  intro xs
  have distinct : Function.Injective xs := WhirDomain.checked (by omega) pos half
  refine ⟨_,bound profile tag L rows init step start (fun pre => checked xs (k-1) c.A (T pre)) _
    (fun pre => line c xs distinct ok (T pre)) q,?_⟩
  intro u outside m pre t len draws v folded
  have ka := (WhirClassicalRounds.numeric c).1.1
  have hk := c.degree
  exact transfer xs distinct hk (by omega) (T pre) (init pre) v t
    (fun h => outside ⟨m,pre,t,len,draws,h⟩)

/-- Weighted Boolean-row evaluation and one or more DEEP evaluations
form one joint linear map. -/
def deep {d : ℕ} (alpha : Fin d → K) : K[X] →ₗ[K] (Fin d → K) where
  toFun p i := p.eval (alpha i)
  map_add' p q := by ext; simp
  map_smul' z p := by ext; simp

def measurements {d : ℕ} (weight : K[X] →ₗ[K] K) (alpha : Fin d → K) :=
  weight.prod (deep alpha)

theorem measures {d : ℕ} (weight : K[X] →ₗ[K] K) (alpha : Fin d → K) (p : K[X])
    (claim : K × (Fin d → K)) :
    measurements weight alpha p = claim ↔
      weight p = claim.1 ∧ ∀ i, p.eval (alpha i) = claim.2 i := by
  rw [Prod.ext_iff,funext_iff]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirRowClaims
