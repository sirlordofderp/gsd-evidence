import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Basic

namespace UCFH.AcquisitionBarrier

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

def delta (p x : X) : Bool := decide (x = p)

def HasPeriod (f : X → Bool) (h : X) : Prop := ∀ x, f (x+h) = f x

def SameFuture (f : X → Bool) (x y : X) : Prop := ∀ a, f (x+a) = f (y+a)

theorem delta_period (p h : X) : HasPeriod (delta p) h ↔ h = 0 := by
  constructor
  · intro hh
    have he := hh p
    have ht : delta p (p+h) = true := by simpa [delta] using he
    have hz : p+h = p := of_decide_eq_true ht
    exact add_left_cancel (hz.trans (add_zero p).symm)
  · rintro rfl x
    simp

theorem zero_same_future (x y : X) : SameFuture (fun _ : X => false) x y := by
  intro _
  rfl

theorem delta_same_future (p x y : X) : SameFuture (delta p) x y ↔ x = y := by
  constructor
  · intro h
    let a := p-x
    have hx : x+a=p := by
      dsimp [a]
      rw [add_comm, sub_add_cancel]
    have ht : delta p (y+a) = true := by rw [← h a, hx]; simp [delta]
    have hy : y+a=p := of_decide_eq_true ht
    exact add_right_cancel (hx.trans hy.symm)
  · rintro rfl _
    rfl

theorem delta_agrees_on_omission (queries : Finset X) (p : X) (hp : p ∉ queries) :
    ∀ x ∈ queries, delta p x = false := by
  intro x hx
  have hn : x ≠ p := by
    rintro rfl
    exact hp hx
  simp [delta, hn]

theorem missing_point_distinguishes_contract [Fintype X] (queries : Finset X)
    (h : queries.card < Fintype.card X) :
    ∃ p : X, (∀ x ∈ queries, delta p x = false) ∧ delta p p = true ∧
      (∀ g, HasPeriod (delta p) g ↔ g = 0) ∧
      ∀ x y, SameFuture (delta p) x y ↔ x = y := by
  have hex : ∃ p : X, p ∉ queries := by
    by_contra hn
    have hall (p : X) : p ∈ queries := by
      by_contra hp
      exact hn ⟨p, hp⟩
    have he : queries = Finset.univ := Finset.eq_univ_of_forall hall
    rw [he, Finset.card_univ] at h
    exact (lt_irrefl _) h
  obtain ⟨p,hp⟩ := hex
  exact ⟨p, delta_agrees_on_omission queries p hp, by simp [delta],
    delta_period p, delta_same_future p⟩

#print axioms delta_period
#print axioms delta_same_future
#print axioms delta_agrees_on_omission
#print axioms missing_point_distinguishes_contract

end UCFH.AcquisitionBarrier
