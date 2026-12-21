module
public import FormalProof4FHE.TFHE.PBSLevelSevenMatch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic

inductive CoverTree (K : ℕ) where
  | leaf (idx : Fin K)
  | branch (v : Fin 65) (yes no : CoverTree K)

def verifyTree {K : ℕ} (g65 : Fin 65 → Fin 65 → Bool) (masks : Fin K → ℕ) :
    CoverTree K → (Fin 65 → Bool) → (Fin 65 → Bool) → Bool
  | .leaf idx, req, cand =>
    (List.finRange 65).all fun i => (!(req i || cand i)) || (masks idx).testBit i.val
  | .branch v yes no, req, cand =>
    verifyTree g65 masks yes (fun i => req i || (i == v)) (fun i => cand i && !g65 v i) &&
    verifyTree g65 masks no req (fun i => cand i && !(i == v))

theorem verifyTree_sound {K : ℕ} {g65 : Fin 65 → Fin 65 → Bool} {masks : Fin K → ℕ}
    (t : CoverTree K) {req cand S : Fin 65 → Bool}
    (hv : verifyTree g65 masks t req cand = true)
    (hind : ∀ a b, S a = true → S b = true → g65 a b = false)
    (hreq : ∀ i, req i = true → S i = true)
    (hcand : ∀ i, S i = true → req i = true ∨ cand i = true) :
    ∃ idx : Fin K, ∀ i : Fin 65, S i = true → (masks idx).testBit i.val = true := by
  induction t generalizing req cand with
  | leaf idx =>
    refine ⟨idx, fun i hi => ?_⟩
    have hall := List.all_eq_true.mp hv i (List.mem_finRange i)
    have hrc : (req i || cand i) = true := by
      rcases hcand i hi with h | h <;> simp [h]
    simpa [hrc] using hall
  | branch v yes no ihy ihn =>
    obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.mp hv
    cases hsv : S v
    · refine ihn hn hreq fun i hi => ?_
      rcases hcand i hi with h | h
      · exact .inl h
      · have hne : (i == v) = false := beq_false_of_ne fun he => by rw [he, hsv] at hi; cases hi
        exact .inr (by simp [h, hne])
    · refine ihy hy ?_ ?_
      · intro i hi
        rcases Bool.or_eq_true_iff.mp hi with h | h
        · exact hreq i h
        · rw [beq_iff_eq.mp h]; exact hsv
      · intro i hi
        by_cases he : i = v
        · subst he; exact .inl (by simp)
        · rcases hcand i hi with h | h
          · exact .inl (by simp [h])
          · have hng : g65 v i = false := hind v i hsv hi
            exact .inr (by simp [h, hng])

def inMask (u : ℕ) (x : C) : Bool := u.testBit (fold x).val
def outsideMask (u : ℕ) (x : C) : ℕ := if inMask u x then 0 else 1

theorem cover_indep_list {K : ℕ} {g65 : Fin 65 → Fin 65 → Bool} {masks : Fin K → ℕ}
    (t : CoverTree K) (hv : verifyTree g65 masks t (fun _ => false) (fun _ => true) = true)
    (us : List C) (hind : ∀ a ∈ us, ∀ b ∈ us, g65 (fold a) (fold b) = false) :
    ∃ idx : Fin K, ∀ x ∈ us, outsideMask (masks idx) x = 0 := by
  let S : Fin 65 → Bool := fun i => us.any fun x => fold x == i
  have hs : ∀ a b, S a = true → S b = true → g65 a b = false := by
    intro a b ha hb
    obtain ⟨x, hx, hxa⟩ := List.any_eq_true.mp ha
    obtain ⟨y, hy, hyb⟩ := List.any_eq_true.mp hb
    rw [←beq_iff_eq.mp hxa, ←beq_iff_eq.mp hyb]
    exact hind x hx y hy
  obtain ⟨idx, hidx⟩ := verifyTree_sound t hv hs (fun _ h => by cases h) (fun _ _ => .inr rfl)
  refine ⟨idx, fun x hx => ?_⟩
  have hbit : inMask (masks idx) x = true :=
    hidx (fold x) (List.any_eq_true.mpr ⟨x, hx, BEq.rfl⟩)
  simp [outsideMask, hbit]

def masks1List : List ℕ := [18446812243430473735, 32281802144024100871, 18500787475397214211, 18446744073709551871, 18454625373292331011, 27670129304710152195, 27670116126670454787, 27670116142776582147, 35740566642812256263, 34587645138205409295, 32281802128991715359, 18446774860041420803, 18446744073709552191, 18446778158570012675, 18446744073709552415, 18590868058683752451, 18447025563718713347, 18446744073709552031, 18453499473268047875, 18734974484229394435, 27670129304703860743, 27670124910952316935, 27670124906657349647, 18446955214310211587, 20752587082923245647, 18590872455924957187, 18448995873623908355, 18448996148468260867, 18448996698156965891, 18453499748095623171, 18460254872658771971, 28823037616244916227, 18446744073709553187, 18482772870728908803, 18464758472220606467, 18446744486026936323, 18446752869805719555, 18446753969315250179, 18455751272970584067, 28823037632351043587, 18446744073715845123, 18446744073734721539, 18447869974019047427, 19599665578316398855, 18450122323185893379, 18446851825849073667, 18590859261785456643, 18446884862737514499, 18446814545532944387, 18554830533485920259, 18662916856091770883, 18879089638473990147, 18446744075320164355, 18446744073709563907, 18446744073709814275, 18446744073709554691, 18446744073710601219, 19023204826012976131, 18446744073709557763, 18446744090889551875, 18446744073722134531, 18447025548703039491, 18446744073709555779, 18446744073709568131, 18446744073709617411, 18448432923569815555, 18473765671473774595, 18446779532959547395, 18446745722976993283, 18447026648197890051, 18447166286174617603, 19311435202164686851, 18446744073709576195, 18446744074783326211, 18518801667747545091, 18447307024736714755, 18446744073709649923, 20176126330619822083, 18447588498639683587, 18464758472353251331, 18446744073709748227]
def masks1 (i : Fin 81) : ℕ := masks1List.getD i.val 0

def masks2List : List ℕ := [18446744078004584451, 18446752869804670979, 2251799914348547, 6755399508164611, 31, 18446744080152002563, 18446744086594453507, 18446757267849084931, 18447025552981229571, 27670116114859294723, 15393162788867, 30786325577731, 32281802128991715331, 27670116110564327431, 36028797019226115, 39, 18446744073713745923, 259, 131, 515, 1027, 2051, 4099, 8195, 16387, 32771, 131075, 2305843009213693955, 524291, 1048579, 8388611, 16777219, 134217731, 268435459, 536870915, 35184372088835, 70368744177667, 140737488355331, 562949953421315, 1125899906842627, 67, 1073741827, 17179869187, 34359738371, 68719476739, 137438953475, 274877906947, 549755813891, 1099511627779, 9007199254740995, 18014398509481987, 72057594037927939, 144115188075855875, 288230376151711747, 576460752303423491, 1152921504606846979]
def masks2 (i : Fin 56) : ℕ := masks2List.getD i.val 0

set_option maxRecDepth 20000 in
def tree1 : CoverTree 81 := (.branch ⟨49,by decide⟩ (.branch ⟨30,by decide⟩ (.leaf ⟨75,by decide⟩) (.branch ⟨48,by decide⟩ (.leaf ⟨78,by decide⟩) (.leaf ⟨65,by decide⟩))) (.branch ⟨59,by decide⟩ (.branch ⟨10,by decide⟩ (.leaf ⟨57,by decide⟩) (.branch ⟨58,by decide⟩ (.leaf ⟨71,by decide⟩) (.leaf ⟨77,by decide⟩))) (.branch ⟨10,by decide⟩ (.branch ⟨11,by decide⟩ (.leaf ⟨55,by decide⟩) (.branch ⟨20,by decide⟩ (.leaf ⟨56,by decide⟩) (.leaf ⟨32,by decide⟩))) (.branch ⟨11,by decide⟩ (.branch ⟨12,by decide⟩ (.leaf ⟨58,by decide⟩) (.leaf ⟨40,by decide⟩)) (.branch ⟨15,by decide⟩ (.branch ⟨16,by decide⟩ (.leaf ⟨76,by decide⟩) (.branch ⟨30,by decide⟩ (.leaf ⟨73,by decide⟩) (.leaf ⟨46,by decide⟩))) (.branch ⟨17,by decide⟩ (.branch ⟨16,by decide⟩ (.leaf ⟨80,by decide⟩) (.branch ⟨34,by decide⟩ (.leaf ⟨59,by decide⟩) (.leaf ⟨33,by decide⟩))) (.branch ⟨20,by decide⟩ (.branch ⟨19,by decide⟩ (.leaf ⟨34,by decide⟩) (.branch ⟨54,by decide⟩ (.leaf ⟨34,by decide⟩) (.branch ⟨21,by decide⟩ (.leaf ⟨36,by decide⟩) (.leaf ⟨37,by decide⟩)))) (.branch ⟨39,by decide⟩ (.branch ⟨40,by decide⟩ (.leaf ⟨68,by decide⟩) (.branch ⟨50,by decide⟩ (.leaf ⟨44,by decide⟩) (.leaf ⟨28,by decide⟩))) (.branch ⟨40,by decide⟩ (.branch ⟨48,by decide⟩ (.leaf ⟨69,by decide⟩) (.leaf ⟨13,by decide⟩)) (.branch ⟨47,by decide⟩ (.branch ⟨48,by decide⟩ (.leaf ⟨70,by decide⟩) (.branch ⟨34,by decide⟩ (.leaf ⟨47,by decide⟩) (.leaf ⟨23,by decide⟩))) (.branch ⟨46,by decide⟩ (.branch ⟨23,by decide⟩ (.leaf ⟨23,by decide⟩) (.branch ⟨35,by decide⟩ (.leaf ⟨48,by decide⟩) (.branch ⟨36,by decide⟩ (.leaf ⟨48,by decide⟩) (.leaf ⟨45,by decide⟩)))) (.branch ⟨23,by decide⟩ (.branch ⟨22,by decide⟩ (.leaf ⟨60,by decide⟩) (.branch ⟨24,by decide⟩ (.leaf ⟨41,by decide⟩) (.leaf ⟨19,by decide⟩))) (.branch ⟨35,by decide⟩ (.branch ⟨34,by decide⟩ (.leaf ⟨47,by decide⟩) (.branch ⟨36,by decide⟩ (.leaf ⟨48,by decide⟩) (.leaf ⟨19,by decide⟩))) (.branch ⟨58,by decide⟩ (.branch ⟨12,by decide⟩ (.leaf ⟨19,by decide⟩) (.leaf ⟨51,by decide⟩)) (.branch ⟨12,by decide⟩ (.branch ⟨6,by decide⟩ (.leaf ⟨62,by decide⟩) (.branch ⟨13,by decide⟩ (.leaf ⟨53,by decide⟩) (.leaf ⟨41,by decide⟩))) (.branch ⟨13,by decide⟩ (.branch ⟨14,by decide⟩ (.leaf ⟨72,by decide⟩) (.branch ⟨25,by decide⟩ (.leaf ⟨26,by decide⟩) (.leaf ⟨27,by decide⟩))) (.branch ⟨24,by decide⟩ (.branch ⟨48,by decide⟩ (.leaf ⟨61,by decide⟩) (.leaf ⟨18,by decide⟩)) (.branch ⟨48,by decide⟩ (.leaf ⟨16,by decide⟩) (.branch ⟨16,by decide⟩ (.branch ⟨8,by decide⟩ (.leaf ⟨64,by decide⟩) (.branch ⟨56,by decide⟩ (.leaf ⟨74,by decide⟩) (.leaf ⟨16,by decide⟩))) (.branch ⟨56,by decide⟩ (.branch ⟨28,by decide⟩ (.leaf ⟨50,by decide⟩) (.branch ⟨57,by decide⟩ (.leaf ⟨50,by decide⟩) (.leaf ⟨49,by decide⟩))) (.branch ⟨25,by decide⟩ (.leaf ⟨4,by decide⟩) (.branch ⟨29,by decide⟩ (.branch ⟨30,by decide⟩ (.leaf ⟨52,by decide⟩) (.leaf ⟨15,by decide⟩)) (.branch ⟨57,by decide⟩ (.branch ⟨28,by decide⟩ (.leaf ⟨15,by decide⟩) (.leaf ⟨25,by decide⟩)) (.branch ⟨14,by decide⟩ (.branch ⟨7,by decide⟩ (.leaf ⟨63,by decide⟩) (.branch ⟨28,by decide⟩ (.leaf ⟨15,by decide⟩) (.leaf ⟨25,by decide⟩))) (.branch ⟨28,by decide⟩ (.branch ⟨43,by decide⟩ (.leaf ⟨15,by decide⟩) (.leaf ⟨42,by decide⟩)) (.branch ⟨50,by decide⟩ (.leaf ⟨4,by decide⟩) (.branch ⟨27,by decide⟩ (.branch ⟨54,by decide⟩ (.leaf ⟨79,by decide⟩) (.leaf ⟨4,by decide⟩)) (.branch ⟨51,by decide⟩ (.leaf ⟨29,by decide⟩) (.branch ⟨26,by decide⟩ (.branch ⟨38,by decide⟩ (.leaf ⟨29,by decide⟩) (.leaf ⟨30,by decide⟩)) (.branch ⟨52,by decide⟩ (.branch ⟨38,by decide⟩ (.leaf ⟨29,by decide⟩) (.leaf ⟨30,by decide⟩)) (.branch ⟨38,by decide⟩ (.branch ⟨45,by decide⟩ (.leaf ⟨67,by decide⟩) (.leaf ⟨35,by decide⟩)) (.branch ⟨53,by decide⟩ (.branch ⟨54,by decide⟩ (.leaf ⟨66,by decide⟩) (.leaf ⟨38,by decide⟩)) (.branch ⟨19,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨36,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨37,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨54,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨55,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨18,by decide⟩ (.leaf ⟨54,by decide⟩) (.branch ⟨9,by decide⟩ (.branch ⟨5,by decide⟩ (.leaf ⟨12,by decide⟩) (.leaf ⟨14,by decide⟩)) (.branch ⟨5,by decide⟩ (.leaf ⟨3,by decide⟩) (.branch ⟨6,by decide⟩ (.branch ⟨61,by decide⟩ (.leaf ⟨24,by decide⟩) (.leaf ⟨3,by decide⟩)) (.branch ⟨7,by decide⟩ (.leaf ⟨17,by decide⟩) (.branch ⟨8,by decide⟩ (.branch ⟨60,by decide⟩ (.leaf ⟨43,by decide⟩) (.leaf ⟨14,by decide⟩)) (.branch ⟨4,by decide⟩ (.leaf ⟨10,by decide⟩) (.branch ⟨3,by decide⟩ (.branch ⟨43,by decide⟩ (.leaf ⟨22,by decide⟩) (.leaf ⟨9,by decide⟩)) (.branch ⟨61,by decide⟩ (.leaf ⟨8,by decide⟩) (.branch ⟨21,by decide⟩ (.branch ⟨44,by decide⟩ (.leaf ⟨11,by decide⟩) (.leaf ⟨5,by decide⟩)) (.branch ⟨22,by decide⟩ (.branch ⟨44,by decide⟩ (.leaf ⟨11,by decide⟩) (.leaf ⟨5,by decide⟩)) (.branch ⟨30,by decide⟩ (.branch ⟨60,by decide⟩ (.leaf ⟨31,by decide⟩) (.leaf ⟨6,by decide⟩)) (.branch ⟨60,by decide⟩ (.branch ⟨34,by decide⟩ (.leaf ⟨39,by decide⟩) (.leaf ⟨8,by decide⟩)) (.branch ⟨34,by decide⟩ (.leaf ⟨7,by decide⟩) (.branch ⟨31,by decide⟩ (.leaf ⟨1,by decide⟩) (.branch ⟨33,by decide⟩ (.leaf ⟨1,by decide⟩) (.branch ⟨62,by decide⟩ (.leaf ⟨1,by decide⟩) (.branch ⟨32,by decide⟩ (.leaf ⟨21,by decide⟩) (.branch ⟨63,by decide⟩ (.leaf ⟨20,by decide⟩) (.leaf ⟨0,by decide⟩)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
def tree2 : CoverTree 56 := (.branch ⟨7,by decide⟩ (.leaf ⟨18,by decide⟩) (.branch ⟨8,by decide⟩ (.leaf ⟨17,by decide⟩) (.branch ⟨9,by decide⟩ (.leaf ⟨19,by decide⟩) (.branch ⟨10,by decide⟩ (.leaf ⟨20,by decide⟩) (.branch ⟨11,by decide⟩ (.leaf ⟨21,by decide⟩) (.branch ⟨12,by decide⟩ (.leaf ⟨22,by decide⟩) (.branch ⟨13,by decide⟩ (.leaf ⟨23,by decide⟩) (.branch ⟨14,by decide⟩ (.leaf ⟨24,by decide⟩) (.branch ⟨15,by decide⟩ (.leaf ⟨25,by decide⟩) (.branch ⟨17,by decide⟩ (.leaf ⟨26,by decide⟩) (.branch ⟨19,by decide⟩ (.leaf ⟨28,by decide⟩) (.branch ⟨20,by decide⟩ (.leaf ⟨29,by decide⟩) (.branch ⟨23,by decide⟩ (.leaf ⟨30,by decide⟩) (.branch ⟨24,by decide⟩ (.leaf ⟨31,by decide⟩) (.branch ⟨27,by decide⟩ (.leaf ⟨32,by decide⟩) (.branch ⟨28,by decide⟩ (.leaf ⟨33,by decide⟩) (.branch ⟨29,by decide⟩ (.leaf ⟨34,by decide⟩) (.branch ⟨30,by decide⟩ (.leaf ⟨41,by decide⟩) (.branch ⟨34,by decide⟩ (.leaf ⟨42,by decide⟩) (.branch ⟨35,by decide⟩ (.leaf ⟨43,by decide⟩) (.branch ⟨36,by decide⟩ (.leaf ⟨44,by decide⟩) (.branch ⟨37,by decide⟩ (.leaf ⟨45,by decide⟩) (.branch ⟨38,by decide⟩ (.leaf ⟨46,by decide⟩) (.branch ⟨39,by decide⟩ (.leaf ⟨47,by decide⟩) (.branch ⟨40,by decide⟩ (.leaf ⟨48,by decide⟩) (.branch ⟨45,by decide⟩ (.leaf ⟨35,by decide⟩) (.branch ⟨46,by decide⟩ (.leaf ⟨36,by decide⟩) (.branch ⟨47,by decide⟩ (.leaf ⟨37,by decide⟩) (.branch ⟨49,by decide⟩ (.leaf ⟨38,by decide⟩) (.branch ⟨50,by decide⟩ (.leaf ⟨39,by decide⟩) (.branch ⟨53,by decide⟩ (.leaf ⟨49,by decide⟩) (.branch ⟨54,by decide⟩ (.leaf ⟨50,by decide⟩) (.branch ⟨56,by decide⟩ (.leaf ⟨51,by decide⟩) (.branch ⟨57,by decide⟩ (.leaf ⟨52,by decide⟩) (.branch ⟨58,by decide⟩ (.leaf ⟨53,by decide⟩) (.branch ⟨59,by decide⟩ (.leaf ⟨54,by decide⟩) (.branch ⟨60,by decide⟩ (.leaf ⟨55,by decide⟩) (.branch ⟨61,by decide⟩ (.leaf ⟨27,by decide⟩) (.branch ⟨6,by decide⟩ (.leaf ⟨40,by decide⟩) (.branch ⟨18,by decide⟩ (.leaf ⟨14,by decide⟩) (.branch ⟨55,by decide⟩ (.leaf ⟨14,by decide⟩) (.branch ⟨22,by decide⟩ (.leaf ⟨16,by decide⟩) (.branch ⟨5,by decide⟩ (.leaf ⟨15,by decide⟩) (.branch ⟨16,by decide⟩ (.leaf ⟨0,by decide⟩) (.branch ⟨21,by decide⟩ (.leaf ⟨1,by decide⟩) (.branch ⟨25,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨26,by decide⟩ (.leaf ⟨3,by decide⟩) (.branch ⟨52,by decide⟩ (.leaf ⟨3,by decide⟩) (.branch ⟨51,by decide⟩ (.leaf ⟨2,by decide⟩) (.branch ⟨31,by decide⟩ (.leaf ⟨5,by decide⟩) (.branch ⟨33,by decide⟩ (.leaf ⟨6,by decide⟩) (.branch ⟨48,by decide⟩ (.leaf ⟨8,by decide⟩) (.branch ⟨3,by decide⟩ (.leaf ⟨4,by decide⟩) (.branch ⟨4,by decide⟩ (.leaf ⟨4,by decide⟩) (.branch ⟨2,by decide⟩ (.leaf ⟨13,by decide⟩) (.branch ⟨32,by decide⟩ (.leaf ⟨9,by decide⟩) (.branch ⟨41,by decide⟩ (.leaf ⟨10,by decide⟩) (.branch ⟨44,by decide⟩ (.leaf ⟨11,by decide⟩) (.branch ⟨42,by decide⟩ (.leaf ⟨7,by decide⟩) (.branch ⟨43,by decide⟩ (.leaf ⟨1,by decide⟩) (.leaf ⟨12,by decide⟩)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem mask1_has_one : ∀ idx : Fin 81, outsideMask (masks1 idx) 1 = 0 := by decide +kernel
theorem mask2_has_one : ∀ idx : Fin 56, outsideMask (masks2 idx) 1 = 0 := by decide +kernel

theorem mask1_weight :
    ∀ idx : Fin 81, (∑ x : C, (1/512 : ℚ) ^ outsideMask (masks1 idx) x) ≤ 519/32 := by
  decide +kernel

theorem mask2_weight :
    ∀ idx : Fin 56, (∑ x : C, (1/1024 : ℚ) ^ outsideMask (masks2 idx) x) ≤ 9335/1024 := by
  decide +kernel
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
