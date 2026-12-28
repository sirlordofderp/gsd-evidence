import Mathlib.Tactic
namespace CSC07.Withdrawal

def pos {H Q : Type} (a : H → Q → Prop) (p : Set Q) : Set H :=
  {h | ∀ q ∈ p, a h q}
def neg {H Q : Type} (a : H → Q → Prop) (n : Set Q) : Set H :=
  {h | ∀ q ∈ n, ¬a h q}
def fit {H Q : Type} (a : H → Q → Prop) (p n : Set Q) := pos a p ∩ neg a n
variable {H Q : Type} (a b : H → Q → Prop) (p n : Set Q)
theorem loss (h : ∀ x q, b x q → a x q) :
    fit a p n \ fit b p n = fit a p n \ pos b p := by
  ext x
  simp only [fit, Set.mem_diff, Set.mem_inter_iff, pos, neg, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ha,hnb⟩
    exact ⟨ha,fun hb => hnb ⟨hb,fun q hq bq => ha.2 q hq (h x q bq)⟩⟩
  · rintro ⟨ha,hn⟩
    exact ⟨ha, fun hb => hn hb.1⟩
theorem gain (h : ∀ x q, b x q → a x q) :
    fit b p n \ fit a p n = fit b p n \ neg a n := by
  ext x
  simp only [fit, Set.mem_diff, Set.mem_inter_iff, pos, neg, Set.mem_setOf_eq]
  aesop
-- delete (u,v) only; Booleans encode u/t and hypothesis A/B; 0,1,2 encode v,w,z and yp,yn,yt.
def edge (del x : Bool) (m : Fin 3) : Bool :=
  if x then m == 2 else (m == 0 && !del) || m == 1
def nextE (flip h : Bool) (m y : Fin 3) : Bool :=
  (m == 2 && y == 2 && h == flip) ||
  (if h then (m == 1 && y == 0) || (m == 0 && y == 1) else m == 0 && y == 0)
def support (del flip h x : Bool) (y : Fin 3) : Bool :=
  decide (∃ m : Fin 3, edge del x m = true ∧ nextE flip h m y = true)
def agrees (del flip h : Bool) :=
  support del flip h false 0 && !(support del flip h false 1)
theorem single_deletion_swap :
    ∀ flip del h : Bool, agrees del flip h = (del == h) ∧
      support del flip h true 2 = (h == flip) := by decide
end CSC07.Withdrawal
