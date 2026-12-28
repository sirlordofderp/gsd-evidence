import Mathlib.Tactic

noncomputable section

namespace GSD12.Compass

/-- Numerator over eight of the Bernoulli decoder. Phase convention: 0,1,2,3. -/
def numerator (i : Fin 4) : Nat := if i = 0 then 5 else if i = 2 then 3 else 4

def readout (i : Fin 4) : ℝ := (numerator i : ℝ) / 8

def kernel (i j : Fin 4) : ℝ := if j = i+1 then 1 else 0

theorem stochastic (i : Fin 4) : (∀ j, 0 ≤ kernel i j) ∧ ∑ j, kernel i j = 1 := by
  constructor
  · intro j; simp only [kernel]; split <;> norm_num
  · simp [kernel]

theorem decoder_range (i : Fin 4) : 0 ≤ readout i ∧ readout i ≤ 1 := by
  have h : ∀ x : Fin 4, numerator x ≤ 8 := by decide
  have h' : (numerator i : ℝ) ≤ 8 := by exact_mod_cast h i
  unfold readout
  constructor
  · positivity
  · linarith

def evolved (n : Nat) : Fin 4 → ℝ :=
  Nat.rec readout (fun _ prev i => ∑ j, kernel i j * prev j) n

theorem four_state_attainment (n : Nat) (i : Fin 4) : evolved n i = readout (i + (n : Fin 4)) := by
  induction n generalizing i with
  | zero => simp [evolved]
  | succ n ih =>
    change (∑ j, kernel i j * evolved n j) = _
    simp [kernel, ite_mul, ih, add_assoc, add_comm, add_left_comm]

/-- No unrestricted real factorization through two labels, witnessed on a minor. -/
theorem no_two_static (a : Fin 4 → Fin 2 → ℝ) (b : Fin 2 → Fin 4 → ℝ) :
    ¬ ∀ i j, a i 0 * b 0 j + a i 1 * b 1 j = readout (i+j) := by
  intro h
  let m := fun (i j : Fin 4) => a i 0 * b 0 j + a i 1 * b 1 j
  have z : m 0 0*(m 1 1*m 2 2-m 1 2*m 2 1) - m 0 1*(m 1 0*m 2 2-m 1 2*m 2 0) + m 0 2*(m 1 0*m 2 1-m 1 1*m 2 0) = 0 := by
    dsimp [m]; ring
  have hm : ∀ i j, m i j = readout (i+j) := h
  simp only [hm] at z
  change (5/8:ℝ)*(3/8*(5/8)-4/8*(4/8)) - 4/8*(4/8*(5/8)-4/8*(3/8)) + 3/8*(4/8*(4/8)-3/8*(3/8)) = 0 at z
  norm_num at z

end GSD12.Compass
