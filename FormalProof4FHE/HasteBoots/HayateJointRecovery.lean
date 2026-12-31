module
public import FormalProof4FHE.HasteBoots.HayateJointRates

@[expose] public section
/-! Recover the base-field matrix using only the sampled points, replies
and committed columns. The target is checked after selection. Any
public row present in the received columns is recovered exactly. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

abbrev Matrix (i : Fin 6) (n : ℕ) := Input i → Scales n Goldilocks
abbrev Word (i : Fin 6) (n : ℕ) := Col i → Scales n Goldilocks
abbrev Answers (i : Fin 6) (n : ℕ) := Fin (stage i).samples → Scales n Ext

variable {g : Fin 6 → Goldilocks} {a : Setup} {n : ℕ} {i : Fin 6}

def includeBase {I : Type} (u : I → Scales n Goldilocks) : I → Scales n Ext :=
  fun j h => algebraMap Goldilocks Ext (u j h)

def encoded (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (b : Matrix i n) : Word i n :=
  fun j => bundle (baseCode g a i) j b

theorem commutes (b : Matrix i n) (j : Col i) :
    bundle (code g a i) j (includeBase b) = includeBase (encoded g a i b) j :=
  funext fun h => lifted_base (g i) (a i) j (fun l => b l h)

abbrev candidatesAt (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : Word i n) :=
  candidates (baseCode g a i) (stage i).A y

theorem of_agreements {E I J : Type} [Field E] [Fintype I] [Fintype J] [Fintype E]
    {C : I → (J → E) →ₗ[E] E} {A : ℕ} {u : J → Scales n E} {y : I → Scales n E}
    (s : Finset I) (many : A ≤ s.card) (same : ∀ j ∈ s, bundle C j u = y j) :
    u ∈ candidates C A y := by
  refine mem_filter.mpr ⟨mem_univ _,many.trans (card_le_card ?_)⟩
  exact fun j hj => (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨mem_univ _,same j hj⟩

theorem descent (ok : Good g a) {y : Word i n} {u : Input i → Scales n Ext}
    (h : u ∈ candidates (code g a i) (stage i).A (includeBase y)) :
    ∃ b ∈ candidatesAt g a i y, u = includeBase b := by
  let π : Ext →ₗ[Goldilocks] Goldilocks :=
    (LinearMap.proj 0).comp HayateGoldSix.basis.equivFun.toLinearMap
  have one : π 1 = 1 := by
    change HayateGoldSix.basis.equivFun 1 0 = 1
    rw [← basis_one,HayateGoldSix.basis.equivFun_self,ite_eq_left rfl]
  let b : Matrix i n := fun j r => π (u j r)
  let s := @filter _ (fun j => bundle (code g a i) j u = includeBase y j)
    (fun _ => Classical.propDecidable _) univ
  have many : (stage i).A ≤ s.card := (mem_filter.mp h).2
  have agree (j) (hj : j ∈ s) : bundle (code g a i) j u = includeBase y j :=
    ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj).2
  have same (j) (hj : j ∈ s) : encoded g a i b j = y j := by
    funext r
    change projected (g i) (a i) j (fun l => π (u l r)) = y j r
    rw [← lifted_coord (g i) (a i) j π (fun l => u l r)]
    change π (bundle (code g a i) j u r) = y j r
    rw [agree j hj]
    change π (algebraMap Goldilocks Ext (y j r)) = y j r
    rw [Algebra.algebraMap_eq_smul_one,map_smul,one,smul_eq_mul,mul_one]
  have small : (stage i).w < Fintype.card Ext := by
    rw [order]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  refine ⟨b,of_agreements s many same,
    list_distance (C := bundle (code g a i)) (short ok _) small s (subset_univ _) many ?_⟩
  · intro j hj
    rw [agree j hj,commutes]
    funext r
    simp only [includeBase,same j hj]

theorem ascends {y : Word i n} {b : Matrix i n} (h : b ∈ candidatesAt g a i y) :
    includeBase b ∈ candidates (code g a i) (stage i).A (includeBase y) := by
  refine of_agreements _ (mem_filter.mp h).2 ?_
  intro j hj
  have eq : encoded g a i b j = y j :=
    ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj).2
  rw [commutes]
  funext r
  simp only [includeBase,eq]

theorem known_row (ok : Good g a) {y : Word i n} {b : Matrix i n}
    (h : b ∈ candidatesAt g a i y) (r : Fin n) (row : Input i → Goldilocks)
    (known : ∀ j, y j r = baseCode g a i j row) : (fun l => b l r) = row := by
  have small : (stage i).w < Fintype.card Goldilocks := by
    rw [goldilocks_card]
    exact lt_of_le_of_lt (params i).2.2.2.1 (by decide +kernel)
  refine list_distance (C := baseCode g a i) (ok i).2 small _ (subset_univ _)
    (mem_filter.mp h).2 ?_
  intro j hj
  have eq : encoded g a i b j = y j :=
    ((@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj).2
  exact (congrFun eq r).trans (known j)

def compatible (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : Word i n)
    (z : Samples i Ext) (r : Answers i n) :=
  (candidatesAt g a i y).filter fun b => read (idx i) z (includeBase b) = r

def decode (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : Word i n)
    (z : Samples i Ext) (r : Answers i n) : Option (Matrix i n) :=
  if h : (compatible g a i y z r).Nonempty then some h.choose else none

def recovered (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : Word i n)
    (w : Input i → Ext) (v : Scales n Ext) (z : Samples i Ext) (r : Answers i n) :=
  ∃ b, compatible g a i y z r = {b} ∧ decode g a i y z r = some b ∧
    ∀ l, dot w (fun j => includeBase b j l) = v l

theorem recover (ok : Good g a) {y : Word i n} {w : Input i → Ext}
    {v : Scales n Ext} {z : Samples i Ext} {r : Answers i n}
    (clean : SamplesOK g a i (includeBase y) w z)
    (h : ∃ u, accurate (code g a i) (stage i).A (idx i) (includeBase y) w v z r u) :
    recovered g a i y w v z r := by
  obtain ⟨u,hu,hr,ht⟩ := h
  obtain ⟨b,hb,rfl⟩ := descent ok hu
  have mem : b ∈ compatible g a i y z r := mem_filter.mpr ⟨hb,hr⟩
  have single (d) (hd : d ∈ compatible g a i y z r) : d = b := by
    obtain ⟨near,eq⟩ := mem_filter.mp hd
    have same : includeBase d = includeBase b := Classical.byContradiction fun ne =>
      clean.2 ⟨_,ascends near,_,hu,ne,eq.trans hr.symm⟩
    exact funext fun j => funext fun l =>
      (algebraMap Goldilocks Ext).injective (congrFun (congrFun same j) l)
  refine ⟨b,eq_singleton_iff_unique_mem.mpr ⟨mem,single⟩,?_,ht⟩
  have ex : (compatible g a i y z r).Nonempty := ⟨b,mem⟩
  rw [decode,dite_eq_left ex,single _ ex.choose_spec]

/-- The same statement covers public and witness rows. A key row
can be checked independently of the contents of all other slots. -/
def success (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) (y : Word i n)
    (w : Input i → Ext) (v : Scales n Ext) (z : Samples i Ext) (r : Answers i n) :=
  recovered g a i y w v z r ∧
    ∀ l : Fin n, ∀ u : Input i → Goldilocks, (∀ j, y j l = baseCode g a i j u) →
      dot w (fun j => algebraMap Goldilocks Ext (u j)) = v l ∧
      ∀ t, point (idx i) (z t) (fun j => algebraMap Goldilocks Ext (u j)) = r t l

theorem success_of_recovered (ok : Good g a) {y : Word i n} {w : Input i → Ext}
    {v : Scales n Ext} {z : Samples i Ext} {r : Answers i n}
    (h : recovered g a i y w v z r) : success g a i y w v z r := by
  refine ⟨h,?_⟩
  obtain ⟨b,one,_,ht⟩ := h
  have mem : b ∈ compatible g a i y z r := by rw [one]; simp
  obtain ⟨hb,hr⟩ := mem_filter.mp mem
  intro l u known
  rw [← known_row ok hb l u known]
  exact ⟨ht l,fun t => congrFun (congrFun hr t) l⟩

theorem success.encoded_all {b : Matrix i n} {w : Input i → Ext}
    {v : Scales n Ext} {z : Samples i Ext} {r : Answers i n}
    (h : success g a i (encoded g a i b) w v z r) :
    (∀ l, dot w (fun j => includeBase b j l) = v l) ∧ read (idx i) z (includeBase b) = r :=
  ⟨fun l => (h.2 l (fun j => b j l) (fun _ => rfl)).1, funext fun t => funext fun l =>
    (h.2 l (fun j => b j l) (fun _ => rfl)).2 t⟩

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
