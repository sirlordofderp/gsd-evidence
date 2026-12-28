import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
namespace GSD7.Shard
abbrev Summary (u o : Nat) := Fin (u+1) × Finset (Fin o)
def obs {u o} (x : Summary u o) (t : Finset (Fin o)) := x.1.val + (x.2 ∪ t).card
theorem distinguish {u o} (x y : Summary u o)
    (same : ∀ t : Finset (Fin o), t.card ≤ 1 → obs x t = obs y t) : x = y := by
  have h := same ∅ (by simp)
  simp [obs] at h
  have hs : x.2 = y.2 := by
    ext i
    have H := same {i} (by simp)
    have uni (t : Finset (Fin o)) : t ∪ {i} = insert i t := by ext j; simp [or_comm]
    simp only [obs, uni] at H
    by_cases hx : i ∈ x.2 <;> by_cases hy : i ∈ y.2
    · simp [hx,hy]
    · rw [Finset.insert_eq_of_mem hx,Finset.card_insert_of_not_mem hy] at H
      omega
    · rw [Finset.card_insert_of_not_mem hx,Finset.insert_eq_of_mem hy] at H
      omega
    · simp [hx,hy]
  exact Prod.ext (Fin.ext (by rw [hs] at h; omega)) hs

theorem message_lower {u o} {M : Type} [Fintype M] (enc : Summary u o → M)
    (dec : M → Finset (Fin o) → Nat)
    (exact_ : ∀ x t, t.card ≤ 1 → dec (enc x) t = obs x t) :
    (u+1)*2^o ≤ Fintype.card M := by
  have inj : Function.Injective enc := by
    intro x y e; apply distinguish
    intro t ht; rw [← exact_ x t ht, e, exact_ y t ht]
  simpa [Summary] using Fintype.card_le_of_injective enc inj

theorem attainable (u o : Nat) : Fintype.card (Summary u o) = (u+1)*2^o ∧
    ∃ (enc : Summary u o → Summary u o) (dec : Summary u o → Finset (Fin o) → Nat),
    ∀ x t, dec (enc x) t = obs x t := by
  exact ⟨by simp [Summary],id,obs,fun _ _ => rfl⟩
end GSD7.Shard

#print axioms GSD7.Shard.distinguish
#print axioms GSD7.Shard.message_lower
#print axioms GSD7.Shard.attainable
