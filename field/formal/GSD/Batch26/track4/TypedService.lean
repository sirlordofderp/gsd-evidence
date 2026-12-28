import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Ω100 C52/G6. Static finite typed requests with a disclosed Boolean word.
   A partial deterministic service may abstain; no further observations. -/
namespace GSD.B26.TypedService

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

/-- Giving an answer is optional, but any answer given must match the bit. -/
def Safe (enc : (I → Bool) → L) (dec : L → I → Option Bool) : Prop :=
  ∀ x i b, dec (enc x) i = some b → x i = b

def served (dec : L → I → Option Bool) (l : L) : Finset I :=
  Finset.univ.filter fun i => (dec l i).isSome

theorem fiber_capacity (enc : (I → Bool) → L) (dec : L → I → Option Bool)
    (hs : Safe enc dec) (l : L) :
    Fintype.card {x // enc x = l} ≤ 2 ^ (Fintype.card I - (served dec l).card) := by
  classical
  let J := served dec l
  let rest : {x // enc x = l} → (↥(Jᶜ) → Bool) := fun x i => x.val i.val
  have hi : Function.Injective rest := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases h : i ∈ J
    · have h' : (dec l i).isSome := (Finset.mem_filter.mp h).2
      cases hb : dec l i with
      | none => simp [hb] at h'
      | some b =>
        have hx := hs x.val i b (by rw [x.property, hb])
        have hy := hs y.val i b (by rw [y.property, hb])
        exact hx.trans hy.symm
    · exact congrFun he ⟨i, Finset.mem_compl.mpr h⟩
  simpa [J] using Fintype.card_le_of_injective rest hi

theorem minimum_labels (enc : (I → Bool) → L) (dec : L → I → Option Bool)
    (hs : Safe enc dec) (k : ℕ) (hk : k ≤ Fintype.card I)
    (hl : ∀ x, k ≤ (served dec (enc x)).card) : 2 ^ k ≤ Fintype.card L := by
  classical
  let r := Fintype.card I
  have hf (l : L) : Fintype.card {x // enc x = l} ≤ 2 ^ (r-k) := by
    by_cases h : ∃ x, enc x = l
    · obtain ⟨x,rfl⟩ := h
      exact (fiber_capacity enc dec hs (enc x)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hl x) r))
    · haveI : IsEmpty {x // enc x = l} := ⟨fun x => h ⟨x.val,x.property⟩⟩
      simp
  have hcount : 2 ^ r = ∑ l : L, Fintype.card {x // enc x = l} := by
    simpa [r] using (Fintype.card_congr (Equiv.sigmaFiberEquiv enc)).symm
  have ht := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hf l)
  have hle : 2 ^ r ≤ Fintype.card L * 2 ^ (r-k) := by simpa [← hcount] using ht
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (r-k)) _ (Nat.pow_pos (by decide))
  rwa [← pow_add, Nat.add_sub_of_le hk]

theorem fixed_menu_attains (J : Finset I) :
    ∃ (enc : (I → Bool) → (↥J → Bool)) (dec : (↥J → Bool) → I → Option Bool),
      Safe enc dec ∧ (∀ x, served dec (enc x) = J) ∧
      Fintype.card (↥J → Bool) = 2 ^ J.card := by
  classical
  let enc : (I → Bool) → (↥J → Bool) := fun x j => x j.val
  let dec : (↥J → Bool) → I → Option Bool := fun l i => if h : i ∈ J then some (l ⟨i,h⟩) else none
  refine ⟨enc,dec,?_,?_,by simp⟩
  · intro x i b h
    by_cases hi : i ∈ J
    · simpa [enc,dec,hi] using h
    · simp [dec,hi] at h
  · intro x
    ext i
    by_cases hi : i ∈ J <;> simp [served, dec, hi]

theorem every_budget_attains (k : ℕ) (hk : k ≤ Fintype.card I) :
    ∃ (J : Finset I) (enc : (I → Bool) → (↥J → Bool))
      (dec : (↥J → Bool) → I → Option Bool), Safe enc dec ∧
      (∀ x, (served dec (enc x)).card = k) ∧ Fintype.card (↥J → Bool) = 2 ^ k := by
  classical
  obtain ⟨J, _, hJ⟩ := (Finset.le_card_iff_exists_subset_card
    (s := (Finset.univ : Finset I)) (n := k)).mp (by simpa using hk)
  obtain ⟨enc, dec, hsafe, hserved, hcard⟩ := fixed_menu_attains J
  exact ⟨J, enc, dec, hsafe, fun x => (congrArg Finset.card (hserved x)).trans hJ,
    hJ ▸ hcard⟩

end GSD.B26.TypedService
