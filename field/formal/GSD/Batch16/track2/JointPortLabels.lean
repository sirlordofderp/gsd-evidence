import Mathlib.Tactic
namespace GSD16.JointPortLabels
/-! Historical C45E-X1. Two ports, two labels, two equiprobable joint seeds.
A cyclic assignment gives opposite labels; a common assignment copies one bit. -/
def separated (seed port : Bool) : Bool := if port then !seed else seed
def common (seed _port : Bool) : Bool := seed
def hits (f : Bool → Bool) (label : Bool) : Nat :=
  (if f false = label then 1 else 0)+(if f true = label then 1 else 0)
theorem identical_marginals (port label : Bool) :
    hits (fun s => separated s port) label = 1 ∧
    hits (fun s => common s port) label = 1 := by
  cases port <;> cases label <;> decide
theorem two_reads_exact (s : Bool) :
    separated s false ≠ separated s true ∧ common s false = common s true := by
  cases s <;> decide
theorem common_keeps_at_most_one {P L : Type} (final : P → L)
    (hf : Function.Injective final) (old : L) (p q : P)
    (hp : final p = old) (hq : final q = old) : p = q :=
  hf (hp.trans hq.symm)
end GSD16.JointPortLabels
