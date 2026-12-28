import Mathlib.Tactic

namespace GSD10.TagSlice

theorem sum_zero_iff (l : List ℕ) : l.sum=0 ↔ ∀ i ∈ l, i=0 := by
  induction l with
  | nil => simp
  | cons h l ih =>
    simp only [List.sum_cons,Nat.add_eq_zero,List.mem_cons,forall_eq_or_imp,ih]

theorem one_decomposition (l : List ℕ) (h : l.sum=1) :
    ∃ u v : List ℕ, l=u++1::v ∧ u.sum=0 ∧ v.sum=0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.sum_cons] at h
    by_cases ha : a=0
    · subst a
      obtain ⟨u,v,e,hu,hv⟩ := ih (by omega)
      exact ⟨0::u,v,by simp [e],by simp [hu],hv⟩
    · have : a=1 := by omega
      subst a
      exact ⟨[],l,by simp,by simp,by omega⟩

theorem one_converse (u v : List ℕ) (hu : u.sum=0) (hv : v.sum=0) :
    (u++1::v).sum=1 := by simp [List.sum_append,hu,hv]

end GSD10.TagSlice
