import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

namespace GSD9.Voltage
variable {V G : Type*} [AddCommGroup G]
def integral (w : V → V → G) (v : V) : List V → G
  | [] => 0
  | a :: p => w v a + integral w a p
def finish (v : V) : List V → V
  | [] => v
  | a :: p => finish a p
def regauge (w : V → V → G) (s : V → G) (u v : V) := w u v + s v - s u

theorem transport (w : V → V → G) (s : V → G) (v : V) (p : List V) :
    integral (regauge w s) v p = integral w v p + s (finish v p) - s v := by
  induction p generalizing v with
  | nil => simp [integral,finish]
  | cons a p ih => simp only [integral,finish,regauge,ih]; abel

theorem loop_invariant (w : V → V → G) (s : V → G) (v : V) (p : List V)
    (closed : finish v p = v) : integral (regauge w s) v p = integral w v p := by
  rw [transport,closed]; abel

theorem normalized_edge (w : V → V → G) (s : V → G) (u v : V)
    (h : s v = s u - w u v) : regauge w s u v = 0 := by rw [regauge,h]; abel

end GSD9.Voltage
