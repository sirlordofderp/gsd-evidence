import MathlibANFChart
import MathlibWalsh
namespace UCFH.ANFBijection
open UCFH.BooleanANF UCFH.ANFChart UCFH.Wave33

def unchart : (n : Nat) → Vec n → Cube n
  | 0, _ => ()
  | n+1, x => (if x 0 = 1 then true else false, unchart n fun i => x i.succ)

theorem unchart_chart (n : Nat) (x : Cube n) : unchart n (chart n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨b,t⟩
    cases b <;> simp [chart, unchart, ih t, Fin.cases_succ]

theorem chart_unchart (n : Nat) (x : Vec n) : chart n (unchart n x) = x := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rcases zmod_two_cases (x 0) with h | h <;> simp [chart, unchart, h]
    · simpa [chart, unchart] using congrFun (ih (fun j => x j.succ)) j

def cubeEquiv (n : Nat) : Cube n ≃ Vec n where
  toFun := chart n
  invFun := unchart n
  left_inv := unchart_chart n
  right_inv := chart_unchart n

theorem restrictChart_injective (n : Nat) : Function.Injective (restrictChart n) := by
  intro f g h
  funext x
  have hx := congrFun h (unchart n x)
  change f (chart n (unchart n x)) = g (chart n (unchart n x)) at hx
  simpa only [chart_unchart n x] using hx

theorem restrictChart_surjective (n : Nat) : Function.Surjective (restrictChart n) := by
  intro f
  refine ⟨fun x => f (unchart n x), ?_⟩
  funext x
  change f (unchart n (chart n x)) = f x
  rw [unchart_chart]

#print axioms unchart_chart
#print axioms chart_unchart
#print axioms restrictChart_injective
#print axioms restrictChart_surjective
end UCFH.ANFBijection
