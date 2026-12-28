import Lean
namespace CSC09.EvidenceProjections
variable {Q P : Type}
structure State (Q P : Type) where
  support : Q → Bool → P → Prop
  permitted : Bool

def answer (s : State Q P) (q : Q) (sign : Bool) : Prop := ∃ p, s.support q sign p

theorem exact_proofs_force_answers (s t : State Q P)
    (h : ∀ q b p, s.support q b p ↔ t.support q b p) :
    ∀ q b, answer s q b ↔ answer t q b := by
  intro q b
  exact exists_congr (h q b)

private def one (token gate : Bool) : State Unit Bool :=
  ⟨fun _ sign p => sign = true ∧ p = token, gate⟩

theorem same_answer_different_proof :
    (∀ q b, answer (one false true) q b ↔ answer (one true true) q b) ∧
      (one false true).support () true false ∧ ¬(one true true).support () true false := by
  simp [answer,one]

theorem same_proof_different_permission :
    (∀ q b p, (one false true).support q b p ↔ (one false false).support q b p) ∧
    (one false true).permitted ≠ (one false false).permitted := by simp [one]

private def two (neg : Bool) : State Unit Unit :=
  ⟨fun _ sign _ => sign = true ∨ neg = true,true⟩

theorem positive_witness_not_clean_status :
    (two false).support () true () ∧ (two true).support () true () ∧
      ¬answer (two false) () false ∧ answer (two true) () false := by simp [two,answer]

-- A bit at each commit records whether the protected slice equals its initial value.
theorem endpoint_is_not_continuity :
    ∃ clean changed : List Bool,
      clean.head? = changed.head? ∧ clean.getLast? = changed.getLast? ∧
      clean.length = changed.length ∧
      clean.all id = true ∧ changed.all id = false := by
  exact ⟨[true,true,true],[true,false,true],rfl,rfl,rfl,rfl,rfl⟩
end CSC09.EvidenceProjections
