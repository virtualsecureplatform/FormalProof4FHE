import FormalProof4FHE.LWE.GSWOneCircularOperationalSecurity

/-! # Local preprocessing of the product masks in a stored key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PublicCircuit

open GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Switch.Slice.Partial.Graph.Gates.Unread (Entries uses)
open DigitSlice (Observers Noises Secure)

/-! ## Circuits restricted to finite banks of inputs -/

section

variable {X : Type} {S T W : Signals X} {b t : ℕ}
local notation "Bank" => Finset (X → Bool)

/-- With arbitrary fan-out, a circuit can be restricted to any finite output
list. Rebuilding just its used inputs suffices to run the restricted circuit. -/
theorem restrict (h : Builds S T b) (R : Bank) (hr : ↑R ⊆ T) :
    ∃ V : Bank, ↑V ⊆ S ∧ V.card ≤ b + R.card ∧ Builds (↑V : Set (X → Bool)) (↑R : Set (X → Bool)) b := by
  induction h generalizing R with
  | wires h => exact ⟨R,hr.trans h,by simp,.wires (Set.Subset.refl _)⟩
  | constant S z =>
    refine ⟨∅,by simp,by simp,?_⟩
    exact Builds.series (.constant _ z) (.wires hr)
  | @gate S a c ha hc G =>
    rcases R.eq_empty_or_nonempty with rfl|h
    · exact ⟨∅,by simp,by simp,(Builds.wires (Set.Subset.refl _)).budget (by decide)⟩
    refine ⟨{a,c},?_,?_,?_⟩
    · simp [Set.subset_def]
      grind
    · have := Finset.card_pos.mpr h
      have hv := Finset.card_insert_le a ({c} : Bank)
      simp only [Finset.card_singleton] at hv
      omega
    exact Builds.series (.gate (by simp : a ∈ (↑({a,c} : Bank) : Signals X)) (by simp : c ∈
      (↑({a,c} : Bank) : Signals X)) G) (.wires hr)
  | @parallel S T U m n _ _ ih jh =>
    let A := R.filter (· ∈ T)
    let B := R.filter (· ∉ T)
    obtain ⟨V,hv,lv,bv⟩ := ih A (fun _ h ↦ (Finset.mem_filter.mp h).2)
    obtain ⟨Z,hz,lz,bz⟩ := jh B (fun _ h ↦
      (hr (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2)
    refine ⟨V ∪ Z,by simpa using Set.union_subset hv hz,?_,?_⟩
    · have he : A.card + B.card = R.card := Finset.card_filter_add_card_filter_not _
      have := Finset.card_union_le V Z
      omega
    have he : (↑R : Signals X) = ↑A ∪ ↑B := by
      rw [← Finset.coe_union]
      exact congrArg _ (Finset.filter_union_filter_not_eq (· ∈ T) R).symm
    rw [he,Finset.coe_union]
    have bl := Builds.series (Builds.wires (Set.subset_union_left (s := (↑V : Signals X))
      (t := (↑Z : Signals X)))) bv
    have br := Builds.series (Builds.wires (Set.subset_union_right (s := (↑V : Signals X))
      (t := (↑Z : Signals X)))) bz
    simpa only [zero_add] using bl.parallel br
  | series _ _ ih jh =>
    obtain ⟨Z,hz,lz,bz⟩ := jh R hr
    obtain ⟨V,hv,lv,bv⟩ := ih Z hz
    exact ⟨V,hv,by omega,bv.series bz⟩
  | budget _ h ih =>
    obtain ⟨V,hv,lv,bv⟩ := ih R hr
    exact ⟨V,hv,by omega,bv.budget h⟩

theorem recompile (h : Builds S T b) (hw : ∀ v ∈ S, Builds W {v} t)
    {f : X → Bool} (hf : f ∈ T) : Builds W {f} ((b+1)*t+b) := by
  obtain ⟨V,hv,lv,bv⟩ := restrict h {f} (by simpa using hf)
  have ht := bank (S := W) (fun v : V ↦ v.val) (fun v ↦ hw _ (hv v.property))
  have hr : Set.range (fun v : V ↦ v.val) = (↑V : Set (X → Bool)) := by
    ext v
    simp
  rw [hr,Fintype.card_coe] at ht
  simp only [Finset.coe_singleton] at bv
  simp only [Finset.card_singleton] at lv
  exact (ht.series bv).budget (add_le_add_left (Nat.mul_le_mul_right t lv) _)

end

/-! ## Polynomial preprocessing of each input signal -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "view" => StoredParity.Circuit.View k

open Switch.Slice.Partial.Graph.Gates (inputs_used)
open Switch.Slice.Partial.Graph.Gates.Unread (input)

/-- A signal is a circuit on the stored view. Its dependence on product
masks is confined to one pair and one row. The whole response vector
and all public rows can be used in every signal. -/
def signals (t : ℕ) : Signals view :=
  {v | Builds S {v} t ∧ ∃ V : Entries N, V.card ≤ 1 ∧ uses g pub v V}

theorem originals (t : ℕ) : S ⊆ signals k t := by
  intro v hv
  exact ⟨(single hv).budget (Nat.zero_le _),input _ _ hv⟩

theorem local_input {t : ℕ} {v : view → Bool} (hv : Builds S {v} t)
    (hp : uses g pub v ∅) : v ∈ signals k t :=
  ⟨hv,∅,by simp,hp⟩

theorem cost {b t : ℕ} {f : view → Bool} (h : Builds (signals k t) {f} b) :
    Builds S {f} ((b+1)*t+b) :=
  recompile h (fun _ hv ↦ hv.1) rfl

theorem footprint {b t : ℕ} {f : view → Bool} (h : Builds (signals k t) {f} b) :
    ∃ V : Entries N, V.card ≤ b+1 ∧ uses g pub f V := by
  obtain ⟨L,hl,ll,dl⟩ := inputs_used h {f} (by simp)
  choose! B hb hr using (fun v (h : v ∈ L) ↦ (hl h).2)
  refine ⟨L.biUnion B,?_,?_⟩
  · refine (Finset.card_biUnion_le (s := L) (t := B)).trans ((Finset.sum_le_sum hb).trans ?_)
    simpa [add_comm] using ll
  intro X Y he
  refine dl _ _ (fun v hv ↦ hr v hv X Y ⟨he.1,?_⟩) f (by simp)
  exact fun i j hi ↦ he.2 i j fun u z hz ↦ Finset.mem_biUnion.mpr ⟨v,hv,hi u z hz⟩

theorem reads {d b t : ℕ} {f : view → Bool} (h : Builds (signals k t) {f} b)
    (hb : NativeSize.Limit k d b) : NativeSize.Reads k d f := by
  obtain ⟨V,hv,hr⟩ := footprint k h
  obtain ⟨A,hd,ha⟩ := NativeSize.block k hb V hv
  exact ⟨A,V,hd,ha,hr⟩

theorem compile {b t : ℕ} {f : ViewObserver k} (h : Mixture (signals k t) f b) :
    Mixture S f ((b+1)*t+b) := by
  obtain ⟨I,hi,w,u,hw,hm,hu,he⟩ := h
  exact ⟨I,hi,w,u,hw,hm,fun i ↦ cost k (hu i),he⟩

noncomputable def workPoly (P T : Polynomial ℕ) := (P+1)*T+P

theorem work_eval (P T : Polynomial ℕ) :
    (workPoly P T).eval k = (P.eval k + 1)*T.eval k + P.eval k := by
  simp [workPoly]

end

end FormalProof4FHE.LWE.GSWOneCircular.PublicCircuit
