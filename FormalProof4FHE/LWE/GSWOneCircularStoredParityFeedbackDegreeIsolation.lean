import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDegreeRules

/-! # Isolating one output of a low-degree map by successive Boolean tests -/

open scoped Classical BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree.Isolation
open Prediction (Bits)
open Eliminate (Map)

variable {n d : ℕ}

abbrev Test (A : Map n) (d : ℕ) (y : Bits n) :=
  {h : Bits n → Bool // Low d (fun x ↦ h (A x)) ∧ h y = false}

variable {A : Map n} (ha : ∀ i, Low d (fun x ↦ A x i)) (y : Bits n)
include ha

theorem balanced (z : Bits n) (hz : z ≠ y) :
    2 * (∑ h : Test A d y, if h.val z then 0 else 1) = Fintype.card (Test A d y) := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ y i := by
    by_contra! h
    exact hz (funext h)
  let swap : Test A d y → Test A d y := fun h ↦
    ⟨fun u ↦ h.val u ^^ (u i ^^ y i),
      add h.property.1 (add (ha i) (constant d _)),by simp [h.property.2]⟩
  have inv : Function.Involutive swap := by
    intro h
    apply Subtype.ext
    funext x
    simp [swap]
  let e : Equiv.Perm (Test A d y) := ⟨swap,swap,inv,inv⟩
  let w := fun h : Test A d y ↦ if h.val z then 0 else 1
  have he : (∑ h, w (swap h)) = ∑ h, w h :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hs (h : Test A d y) : w h + w (swap h) = 1 := by
    have h1 : (z i ^^ y i) = true := by simpa using hi
    simp only [w,swap,h1]
    cases h.val z <;> simp
  change 2 * (∑ h, w h) = _
  rw [two_mul]
  calc
    _ = ∑ h, (w h + w (swap h)) := by rw [Finset.sum_add_distrib,he]
    _ = _ := by simp [hs]

theorem halve (S : Finset (Bits n)) (hy : y ∉ S) :
    ∃ h : Test A d y, 2 * (S.filter (fun z ↦ h.val z = false)).card ≤ S.card := by
  have : Nonempty (Test A d y) := ⟨⟨fun _ ↦ false,constant d _,rfl⟩⟩
  let w := fun (h : Test A d y) (z : Bits n) ↦ if h.val z then 0 else 1
  have hw (h : Test A d y) : (S.filter (fun z ↦ h.val z = false)).card = ∑ z ∈ S, w h z := by
    have hsum : (S.filter fun z ↦ h.val z = false).card =
        ∑ _z ∈ S.filter (fun z ↦ h.val z = false), (1:ℕ) := by simp
    rw [hsum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    unfold w
    cases h.val z <;> simp
  by_contra! h
  simp_rw [hw] at h
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ ↦ h a)
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum] at ht
  have he (z : Bits n) (hz : z ∈ S) : 2 * ∑ a, w a z = Fintype.card (Test A d y) :=
    balanced ha y z (by rintro rfl; contradiction)
  rw [Finset.sum_congr rfl he] at ht
  simp [mul_comm] at ht

theorem separate (r : ℕ) (S : Finset (Bits n)) (hy : y ∉ S) (hc : S.card < 2^r) :
    ∃ h : Bits n → Bool, Low (d*r) (fun x ↦ h (A x)) ∧
      h y = true ∧ ∀ z ∈ S, h z = false := by
  induction r generalizing S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    exact ⟨fun _ ↦ true,constant _ _,rfl,by simp [he]⟩
  | succ r ih =>
    obtain ⟨a,ha'⟩ := halve ha y S hy
    let T := S.filter fun z ↦ a.val z = false
    have ht : T.card < 2^r := by
      rw [pow_succ'] at hc
      exact (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp (ha'.trans_lt hc)
    obtain ⟨h,hl,he,hz⟩ := ih T (fun hm ↦ hy (Finset.mem_filter.mp hm).1) ht
    refine ⟨fun z ↦ h z && (a.val z ^^ true),?_,by simp [he,a.property.2],?_⟩
    · rw [Nat.mul_succ]
      exact product hl (add a.property.1 (constant d true))
    intro z hm
    cases hu : a.val z
    · simp [hz z (Finset.mem_filter.mpr ⟨hm,hu⟩)]
    simp [hu]

theorem fiber (s : Bits n) (r : ℕ) (hc : (Finset.univ.image A).card ≤ 2^r) :
    Low (d*r) (fun x ↦ decide (A x = A s)) := by
  let S := Finset.univ.image A
  have hm : A s ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨h,hl,he,hz⟩ := separate ha (A s) r (S.erase (A s)) (Finset.notMem_erase _ _)
    ((Finset.card_erase_lt_of_mem hm).trans_le hc)
  have hh (x) : decide (A x = A s) = h (A x) := by
    by_cases ha' : A x = A s
    · simp [ha',he]
    rw [hz _ (Finset.mem_erase.mpr ⟨ha',Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)]
    simp [ha']
  simp_rw [hh]
  exact hl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Degree.Isolation
