module
public import FormalProof4FHE.HasteBoots.HayateSwitchClaims

@[expose] public section
/-! Independent row coefficients in the joint projected opening.
A coefficient vector is translated along one axis at a time. The
additional slots keep previously recovered rows on the *same* agreeing
columns as the mixed row. The observation family includes the target. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

variable {E I J U : Type} [Field E] {n : ℕ}

abbrev Scales (n : ℕ) (E : Type) := Fin n → E
abbrev Slots (n : ℕ) := Option (Fin n)

def axis (i : Fin n) (x : E) : Scales n E := fun j => if j = i then x else 0

def view (k : ℕ) (b y : Scales n E) : Slots n → E
  | none => dot b y
  | some i => if i.val < k then y i else 0

def direction (i : Fin n) (y : Scales n E) : Slots n → E
  | none => y i
  | some _ => 0

theorem translate (k : ℕ) (b y : Scales n E) (i : Fin n) (x : E) :
    view k (b + axis i x) y = line (view k b y) (direction i y) x := by
  funext j
  cases j <;> simp [view,axis,direction,line,dot,add_mul,sum_add_distrib,ite_mul]

def restore (i : Fin n) (a d : Slots n → E) : Slots n → E
  | none => a none
  | some j => if j = i then d none else a (some j)

theorem restored (i : Fin n) (b y : Scales n E) :
    restore i (view i.val b y) (direction i y) = view (i.val+1) b y := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    by_cases eq : j = i
    · simp [restore,view,direction,eq]
    have ne := Fin.val_ne_of_ne eq
    simp [restore,view,eq,show j.val < i.val + 1 ↔ j.val < i.val by omega]

def observeAll {R : Type} (O : U → (J → E) →ₗ[E] E) :
    (J → R → E) →ₗ[E] (U → R → E) := LinearMap.pi (bundle O)

theorem bundle_restore (C : I → (J → E) →ₗ[E] E) (i : Fin n)
    (a d : J → Slots n → E) (j : I) :
    bundle C j (fun l => restore i (a l) (d l)) =
      restore i (bundle C j a) (bundle C j d) := by
  funext z
  cases z with
  | none => rfl
  | some u =>
    by_cases h : u = i <;> simp only [bundle,LinearMap.coe_mk,AddHom.coe_mk,restore,h,↓reduceIte]

variable [Fintype I] (C : I → (J → E) →ₗ[E] E) (A : ℕ)
    (O : U → (J → E) →ₗ[E] E) (y : I → Scales n E) (r : U → Scales n E)

def feasible (k : ℕ) (b : Scales n E) : Prop :=
  ∃ a : J → Slots n → E, observeAll O a = (fun u => view k b (r u)) ∧
    A ≤ (univ.filter fun j => bundle C j a = view k b (y j)).card

theorem lift_axis (i : Fin n) (b : Scales n E) (a d : J → Slots n → E)
    (h : joint univ (bundle C) (observeAll O)
      (fun j => view i.val b (y j)) (fun j => direction i (y j))
      (fun u => view i.val b (r u)) (fun u => direction i (r u)) A a d) :
    feasible C A O y r (i.val+1) b := by
  refine ⟨fun l => restore i (a l) (d l),?_,h.2.2.trans (card_le_card ?_)⟩
  · funext u
    change bundle O u _ = _
    rw [bundle_restore,show bundle O u a = _ from congrFun h.1 u,
      show bundle O u d = _ from congrFun h.2.1 u,restored]
  · intro j hj
    obtain ⟨hj,ha,hd⟩ := (@mem_filter _ _ (fun _ => @instDecidableAnd _ _
      (Classical.propDecidable _) (Classical.propDecidable _)) _ _).mp hj
    exact mem_filter.mpr ⟨hj,by rw [bundle_restore,ha,hd,restored]⟩

/-- A larger line threshold than the minimum incidence threshold is
useful when one draw supplies *all* the independent coefficients. -/
theorem line_bound {F V W Y X : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup Y] [Module F Y]
    (cols : Finset X) (code : X → V →ₗ[F] W) (f g : X → W) (limit : ℕ)
    {entries : Finset (F × V)} (listed : covers cols code f g A entries)
    (cap : A ≤ cols.card) (room : cols.card - A + 1 ≤ limit) (obs : V →ₗ[F] Y)
    (few : (remaining entries obs).card < limit.choose 2)
    (u v : Y) (none : ¬ ∃ a d, joint cols code obs f g u v A a d)
    (s : Finset F) (child : ∀ z ∈ s, ∃ w, candidate cols code obs f g u v A z w) :
    s.card ≤ limit := by
  by_contra! big
  have sel : ∀ z, ∃ w, z ∈ s → candidate cols code obs f g u v A z w := by
    intro z
    by_cases hz : z ∈ s
    · exact (child z hz).imp (fun _ h _ => h)
    · exact ⟨0,by simp [hz]⟩
  choose w hw using sel
  by_cases straightLine : straight w s
  · obtain ⟨a,d,h⟩ := straightLine
    exact none ⟨a,d,backward cols code obs f g u v A cap s (by omega) a d
      (fun z hz => h z hz ▸ hw z hz)⟩
  have bound := charge entries obs s w (fun z hz => listed z _ (hw z hz).2)
    ⟨u,v,fun z hz => (hw z hz).1⟩
  exact few.not_ge ((Nat.choose_le_choose 2 (by omega : limit ≤ s.card - 1)).trans
    ((count straightLine).trans bound))

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
