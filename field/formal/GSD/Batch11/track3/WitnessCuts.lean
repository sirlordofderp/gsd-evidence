import Mathlib.Data.Set.Basic

namespace GSD11.WitnessCuts

/-- A bad pair is one whose target discrepancy exceeds the admitted diameter. -/
def Safe {X J Y : Type*} (bad : X → X → Prop) (obs : J → X → Y) (menu : Set J) :=
  ∀ x y, (∀ j ∈ menu, obs j x = obs j y) → ¬bad x y

def cut {X J Y : Type*} (obs : J → X → Y) (x y : X) : Set J :=
  {j | obs j x ≠ obs j y}

theorem safe_iff_hits {X J Y : Type*} (bad : X → X → Prop) (obs : J → X → Y) (menu : Set J) :
    Safe bad obs menu ↔ ∀ x y, bad x y → ∃ j ∈ menu, j ∈ cut obs x y := by
  classical
  constructor
  · intro hs x y hb
    by_contra hn
    apply hs x y _ hb
    intro j hj
    by_contra hne
    exact hn ⟨j,hj,hne⟩
  · intro hh x y he hb
    obtain ⟨j,hj,hne⟩ := hh x y hb
    exact hne (he j hj)

theorem failed_candidate_eliminated {X J Y : Type*} (bad : X → X → Prop) (obs : J → X → Y)
    {menu : Set J} (hf : ¬ Safe bad obs menu) :
    ∃ x y, bad x y ∧ (∀ j ∈ menu, j ∉ cut obs x y) ∧
      ∀ safe, Safe bad obs safe → ∃ j ∈ safe, j ∈ cut obs x y := by
  classical
  rw [safe_iff_hits] at hf
  push_neg at hf
  obtain ⟨x,y,hb,hno⟩ := hf
  exact ⟨x,y,hb,hno,fun s hs => (safe_iff_hits bad obs s).mp hs x y hb⟩

theorem optimum_from_restricted_cuts {X J Y : Type*} (bad sampled : X → X → Prop) (obs : J → X → Y)
    (cost : Set J → Nat) (cand : Set J) (sound : ∀ x y, sampled x y → bad x y)
    (hs : Safe bad obs cand) (hm : ∀ s, Safe sampled obs s → cost cand ≤ cost s) :
    Safe bad obs cand ∧ ∀ s, Safe bad obs s → cost cand ≤ cost s :=
  ⟨hs, fun s h => hm s (fun x y he hb => h x y he (sound x y hb))⟩

end GSD11.WitnessCuts
