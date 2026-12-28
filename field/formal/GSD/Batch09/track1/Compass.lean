import Mathlib.Tactic

namespace GSD9.Compass
def cos4 (i : Fin 4) : Int := if i = 0 then 1 else if i = 2 then -1 else 0
def sin4 (i : Fin 4) : Int := if i = 1 then 1 else if i = 3 then -1 else 0
/-- Numerators with common denominator six. -/
def enc (x : Fin 4) (j : Fin 3) : Int :=
  if j = 0 then (2 - cos4 x - sin4 x) else if j = 1 then (cos4 x+2) else (sin4 x+2)
def vx (j : Fin 3) : Int := if j = 1 then 4 else -2
def vy (j : Fin 3) : Int := if j = 2 then 4 else -2
/-- Numerators with common denominator eight. -/
def dec (j : Fin 3) (t : Fin 4) : Int := 4 + (vx j*cos4 t - vy j*sin4 t)

theorem stochastic : ∀ x j, 0 ≤ enc x j ∧ enc x j ≤ 6 := by decide
theorem normalized : ∀ x, enc x 0 + enc x 1 + enc x 2 = 6 := by decide
theorem probabilities : ∀ j t, 0 ≤ dec j t ∧ dec j t ≤ 8 := by decide
theorem realizes : ∀ x t, enc x 0 * dec 0 t + enc x 1 * dec 1 t +
    enc x 2 * dec 2 t = 6 * (4 + cos4 (x+t)) := by decide

end GSD9.Compass
