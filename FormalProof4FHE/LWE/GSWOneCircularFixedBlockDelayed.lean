import FormalProof4FHE.LWE.GSWOneCircularFixedBlockCircuit

/-! # An ordinary sample at every column touching the fixed positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open FirstParity (given)

/-! ## Replacing every incident column by a later independent draw -/

section

variable {k d n : ℕ}
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "Block" => Finset (Fin d)

open FirstSample (cut put)

variable (χ : ProbComp (ZMod (modulus k))) (s : Bits d)

def refill : List (Fin n) → Test → Test
  | [] => id
  | c :: cs => fun F ↦ FirstSample.next c χ s (refill cs F) ∘ cut c

def Outside (cs : List (Fin n)) (X Y : Tr) :=
  ∀ c, c ∉ cs → (∀ i, X.1 i c = Y.1 i c) ∧ X.2 c = Y.2 c

theorem ignore (cs : List (Fin n)) (F : Test) {X Y : Tr} (h : Outside cs X Y) :
    refill χ s cs F X = refill χ s cs F Y := by
  induction cs generalizing X Y with
  | nil =>
    have he : X = Y := Prod.ext
      (Matrix.ext fun i c ↦ (h c (by simp)).1 i) (funext fun c ↦ (h c (by simp)).2)
    rw [he]
  | cons c cs ih =>
    simp only [refill,Function.comp_apply,FirstSample.next]
    apply congrArg (Bind.bind _)
    funext a
    apply congrArg (Bind.bind χ)
    funext e
    apply ih
    intro t ht
    by_cases hv : t = c
    · simp [put,hv]
    have hh := h t (by simp [ht,hv])
    simpa [put,cut,hv,updateCol_ne] using hh

theorem independent (Z : Tag) (cs : List (Fin n)) (hz : ∀ c ∈ cs, Z s c = 0) (F : Test) :
    score (given χ Z s) (refill χ s cs F) = score (given χ Z s) F := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [refill,FirstSample.held c χ s Z (hz c (by simp))]
    exact ih fun t ht ↦ hz t (List.mem_cons_of_mem _ ht)

def delayed (Z : Tag) (U : Block) (cs : List (Fin n)) (F : Test) : ProbComp Bool := do
  let t ← $ᵗ Ks
  let X ← given χ Z (clear U t)
  refill χ (clear U t) cs F X

theorem fresh (Z : Tag) (U : Block) (cs : List (Fin n)) (F : Test)
    (hz : ∀ t, ∀ c ∈ cs, Z (clear U t) c = 0) :
    Sketch.accept (delayed χ Z U cs F) = score (fixed χ Z U) F := by
  rw [marginal,Sketch.accept,delayed,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Finset.expect_congr rfl fun t _ ↦ independent χ _ Z cs (hz t) F

end

/-! ## The exact number of remaining quadratic columns -/

section

open Triangle (rank Index covers)

variable {d r : ℕ}

theorem lift (u : Fin r ↪o Fin d) :
    ∃ l : Index r ↪ Index d, ∀ i j (h : i < j),
      l (rank i j h) = rank (u i) (u j) (u.strictMono h) := by
  choose x y h he using fun c : Index r ↦ covers c
  let f := fun c ↦ rank (u (x c)) (u (y c)) (u.strictMono (h c))
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨hx,hy⟩ := Triangle.unique _ _ hab
    have ex := u.injective hx
    have ey := u.injective hy
    exact (he a).symm.trans ((Fin.ext (by simp [Triangle.rank,ex,ey])).trans (he b))
  refine ⟨⟨f,hf⟩,fun i j hij ↦ ?_⟩
  obtain ⟨hx,hy⟩ := Triangle.unique _ hij (he (rank i j hij))
  change f _ = _
  apply Fin.ext
  change (u (y (rank i j hij))).val.choose 2 + (u (x (rank i j hij))).val = _
  rw [hy,hx]
  rfl

variable (U : Finset (Fin d))

noncomputable def remaining : Finset (Index d) :=
  Finset.univ.filter fun c ↦ ∃ x y : Fin d, ∃ h : x < y, rank x y h = c ∧ x ∉ U ∧ y ∉ U

theorem stays {x y : Fin d} (h : x < y) : rank x y h ∈ remaining U ↔ x ∉ U ∧ y ∉ U := by
  rw [remaining,Finset.mem_filter]
  constructor
  · rintro ⟨_,i,j,hij,he,hi,hj⟩
    obtain ⟨rfl,rfl⟩ := Triangle.unique hij h he
    exact ⟨hi,hj⟩
  exact fun ht ↦ ⟨Finset.mem_univ _,x,y,h,rfl,ht⟩

theorem number : (remaining U).card = (d-U.card).choose 2 := by
  let r := d-U.card
  let E := Uᶜ.orderIsoOfFin (show Uᶜ.card = r by rw [Finset.card_compl,Fintype.card_fin])
  let u : Fin r ↪o Fin d := E.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  obtain ⟨l,hl⟩ := lift u
  have h : remaining U = Finset.univ.map l := by
    ext c
    rw [Finset.mem_map]
    constructor
    · obtain ⟨i,j,hij,rfl⟩ := covers c
      intro hc
      obtain ⟨hi,hj⟩ := (stays U hij).mp hc
      obtain ⟨a,ha⟩ := E.surjective ⟨i,Finset.mem_compl.mpr hi⟩
      obtain ⟨b,hb⟩ := E.surjective ⟨j,Finset.mem_compl.mpr hj⟩
      have ex : u a = i := congrArg Subtype.val ha
      have ey : u b = j := congrArg Subtype.val hb
      have ht : a < b := u.lt_iff_lt.mp (by rwa [ex,ey])
      refine ⟨rank a b ht,Finset.mem_univ _,?_⟩
      rw [hl]
      exact Fin.ext (by simp [Triangle.rank,ex,ey])
    rintro ⟨a,_,rfl⟩
    obtain ⟨i,j,hij,rfl⟩ := covers a
    rw [hl,stays]
    exact ⟨Finset.mem_compl.mp (E i).2,Finset.mem_compl.mp (E j).2⟩
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

noncomputable def ordinary := (remaining U)ᶜ.toList

theorem length : (ordinary U).length = d.choose 2 - (d-U.card).choose 2 := by
  rw [ordinary,Finset.length_toList,Finset.card_compl,number,Fintype.card_fin]

theorem incident {x y : Fin d} (h : x < y) : rank x y h ∈ ordinary U ↔ x ∈ U ∨ y ∈ U := by
  simp only [ordinary,Finset.mem_toList,Finset.mem_compl,stays]
  tauto

end

end FormalProof4FHE.LWE.GSWOneCircular.FixedBlock
