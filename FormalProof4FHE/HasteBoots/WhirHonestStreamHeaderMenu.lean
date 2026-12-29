module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderRisk

@[expose] public section
/-! Bound root-indexed public choices while allowing layout, collector and auxiliary data to vary. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderMenu
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestFourRoots (Roots)
open WhirHonestStreamHeaders (Header roots replace)
open WhirHonestGateTable (Checked inputs)
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestStreamAdvice (Advice)
open WhirHonestLayout (Layout)
open WhirGoldFour (K)
open scoped Classical
noncomputable section
open WhirHonestLayoutCodes (codes counts)
open WhirHonestStreamKeys (key Key fields)
open WhirHonestStreamAlternatives (headers width count keys requests anchor live)
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)

def paths : Finset (Code × Bool) :=
  ((codes.map fun c => (c,false)) ++ ((codes.filter shared).map fun c => (c,true))).toFinset

theorem paths_le : paths.card ≤ 115 := by
  unfold paths
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_append,List.length_map,List.length_map,counts.1,counts.2]

theorem included (b : Request) : (key b).2.2 ∈ paths := by
  have h := WhirHonestLayoutCodes.member b.layout
  rw [paths,List.mem_toFinset,List.mem_append]
  unfold key
  dsimp only
  cases e : b.install && shared (code b.layout)
  · exact Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,(Bool.and_eq_true_iff.mp e).2⟩,rfl⟩)

variable {X : Type} (p : Program X) (route : X → Request)

def settings := (keys p route).image fun k => (k.1,k.2.1)

theorem keyCount : (keys p route).card ≤ (settings p route).card * 115 := by
  let f := fun k : Key => ((k.1,k.2.1),k.2.2)
  have inj : Function.Injective f := by
    rintro ⟨s,a,c⟩ ⟨t,b,d⟩ h
    simpa only [f,Prod.mk.injEq,and_assoc] using h
  have sub : (keys p route).image f ⊆ settings p route ×ˢ paths := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk,?_⟩
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hk
    exact included r
  rw [← Finset.card_image_of_injective _ inj]
  exact (Finset.card_le_card sub).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul_left _ paths_le)

theorem bounded (m : ℕ) (bound : ∀ k ∈ keys p route, ∀ rs, (headers p route k rs).card ≤ m) :
    count p route ≤ (keys p route).card * m := by
  unfold count
  refine (Finset.sum_le_sum (g := fun _ => m) ?_).trans_eq ?_
  · exact fun k hk => Finset.sup_le fun rs _ => bound k hk rs
  · rw [Finset.sum_const,smul_eq_mul]

variable {I : Type} [Fintype I]
    (s : Checked) (a : X → Advice) (l : X → Layout) (install : X → Bool)
    (menu : K → Code → Bool → Roots → I → Header s) (pick : X → Roots → I)

def select (x : X) : Request :=
  let c := code (l x)
  ⟨s,a x,l x,fun rs => menu (a x).generator c (install x && shared c) rs (pick x rs),install x⟩

private theorem atRoot (r : Request) (v g : Roots → Header s) (rs : Roots) (x : X)
    (eq : v rs = g rs) :
    fields r ⟨s,a x,l x,v,install x⟩ rs = fields r ⟨s,a x,l x,g,install x⟩ rs := by
  obtain ⟨t,b,m,h,i⟩ := r
  by_cases e : s = t
  · subst t
    simpa [fields] using eq
  · simp only [fields,dite_eq_right e]

theorem choices :
    let f := select s a l install menu pick
    count p f ≤ (keys p f).card * Fintype.card I := by
  intro f
  apply bounded
  intro k hk rs
  let r := anchor p f k
  obtain ⟨b,hb,hkey⟩ := Finset.mem_image.mp hk
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
  let x₀ := WhirLogSelection.chosen p t
  let answer := fun i : I => fun z : Roots => menu k.2.1 k.2.2.1 k.2.2.2 z i
  let emit := fun i => fields r ⟨s,a x₀,l x₀,answer i,install x₀⟩ rs
  have sub : headers p f k rs ⊆ Finset.univ.image emit := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    have eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    obtain ⟨_,w,rfl,_,_⟩ := Finset.mem_filter.mp hb
    let x := value p w
    refine Finset.mem_image.mpr ⟨pick x rs,Finset.mem_univ _,?_⟩
    refine atRoot s a l install r (answer (pick x rs)) (f x).fields rs x₀ ?_
    · unfold answer
      change key (f x) = k at eq
      rw [← eq]
      rfl
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

omit [Fintype I] in
private theorem settings_le (pool : Finset K) (mem : ∀ x, (a x).generator ∈ pool) :
    (settings p (select s a l install menu pick)).card ≤ pool.card := by
  let f := select s a l install menu pick
  have sub : settings p f ⊆ pool.image (fun g => (s,g)) := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,mem (WhirLogSelection.chosen p t),rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem uniform (pool : Finset K) (mem : ∀ x, (a x).generator ∈ pool) :
    let f := select s a l install menu pick
    law (loss (program p f)) ≤ (pool.card * 115 * Fintype.card I : ℕ) * (1 / 2^78) := by
  intro f
  refine (WhirHonestStreamHeaderRisk.statement p f).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le)
  exact (choices p s a l install menu pick).trans
    (Nat.mul_le_mul_right _ ((keyCount p f).trans
      (Nat.mul_le_mul_right _ (settings_le p s a l install menu pick pool mem))))

theorem fixedGenerator (g : K) (eq : ∀ x, (a x).generator = g) :
    law (loss (program p (select s a l install menu pick))) ≤
      (115 * Fintype.card I : ℕ) * (1 / 2^78) := by
  simpa only [Finset.card_singleton,one_mul] using
    uniform p s a l install menu pick {g} (fun x => Finset.mem_singleton.mpr (eq x))

open Polynomial in
theorem adaptive :
    law (loss (program p (select s a l install menu pick))) ≤
      (115 * Fintype.card I : ℕ) * (1 / 2^62) := by
  let poly : K[X] := Polynomial.X ^ (2^16 : ℕ) - C (-1)
  have deg : poly.natDegree = 2^16 := natDegree_X_pow_sub_C (-1 : K)
  have nz : poly ≠ 0 := fun h => by rw [h,natDegree_zero] at deg; exact (by decide : 0 ≠ (2:ℕ)^16) deg
  have mem (x : X) : (a x).generator ∈ poly.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    simp only [poly,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact (a x).aux.first.half
  have le : poly.roots.toFinset.card ≤ 2^16 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' poly).trans deg.le)
  refine (uniform p s a l install menu pick _ mem).trans ?_
  rw [Nat.mul_assoc,Nat.cast_mul,mul_right_comm]
  rw [mul_comm (↑(115 * Fintype.card I : ℕ) : ENNReal)]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamHeaderMenu
