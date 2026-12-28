import Lean
namespace CSC06.Horizon

/-- Parameter k=n−2. The state types have respectively k+2 and 1+(k+1) values. -/
def cyclic (k t : Nat) : Fin (k+2) :=
  ⟨t%(k+2), Nat.mod_lt _ (by omega)⟩

def transient (k : Nat) : Nat → Option (Fin (k+1))
  | 0 => none
  | t+1 => some ⟨t%(k+1), Nat.mod_lt _ (by omega)⟩

def advance {p : Nat} (z : Fin (p+1)) : Fin (p+1) :=
  ⟨(z.val+1)%(p+1),Nat.mod_lt _ (by omega)⟩

def enter (k : Nat) : Option (Fin (k+1)) → Option (Fin (k+1))
  | none => some ⟨0,by omega⟩
  | some z => some (advance z)

theorem cyclic_law (k t : Nat) : cyclic k (t+1) = advance (cyclic k t) := by
  apply Fin.ext; simp only [cyclic, advance, Nat.mod_add_mod]

theorem transient_law (k t : Nat) : transient k (t+1) = enter k (transient k t) := by
  cases t with
  | zero => simp [transient, enter]
  | succ u =>
    simp only [transient, enter, Option.some.injEq]
    apply Fin.ext; simp only [advance, Nat.mod_add_mod]

def flagA (k t : Nat) : Prop := (cyclic k t).val = k+1
def flagB (k t : Nat) : Prop :=
  match transient k t with
  | none => False
  | some z => z.val = k

private theorem two_periods {p t : Nat} (hp : 0<p) (ht : t < p+p) :
    t%p = p-1 ↔ t = p-1 ∨ t = p+p-1 := by
  by_cases h : t < p
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hp' : p ≤ t := by omega
    rw [Nat.mod_eq_sub_mod hp', Nat.mod_eq_of_lt (show t-p < p by omega)]
    omega

theorem A_through_horizon (k t : Nat) (h : t ≤ 2*k+2) :
    flagA k t ↔ t = k+1 := by
  have ht : t < (k+2)+(k+2) := by omega
  have aux := two_periods (p:=k+2) (by omega) ht
  simp only [flagA, cyclic]
  omega

theorem B_through_horizon (k t : Nat) (h : t ≤ 2*k+2) :
    flagB k t ↔ t = k+1 ∨ t = 2*k+2 := by
  cases t with
  | zero => simp [flagB,transient]
  | succ u =>
    simp only [flagB, transient]
    have ht : u < (k+1)+(k+1) := by omega
    have aux := two_periods (p:=k+1) (by omega) ht
    omega

theorem short_indistinguishable (k t : Nat) (h : t ≤ 2*k+1) :
    flagA k t ↔ flagB k t := by
  rw [A_through_horizon k t (by omega), B_through_horizon k t (by omega)]
  omega

theorem first_divergence (k : Nat) :
    ¬flagA k (2*k+2) ∧ flagB k (2*k+2) := by
  rw [A_through_horizon k _ (by omega), B_through_horizon k _ (by omega)]
  omega

end CSC06.Horizon
