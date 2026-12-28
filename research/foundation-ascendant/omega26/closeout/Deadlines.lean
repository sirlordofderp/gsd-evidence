import Init
namespace Deadline
variable {V : Type} [DecidableEq V]

def swap (a b x : V) := if x = a then b else if x = b then a else x

theorem undo (a b x : V) : swap a b (swap a b x) = x := by
  by_cases e : x = a
  · subst x; by_cases h : b = a <;> simp [swap,h]
  by_cases h : x = b
  · subst x; simp [swap,e]
  simp [swap,e,h]

variable (tag due : V → Nat) (pool : Nat → Nat → List V)
def eligible (i d : Nat) (v : V) : Bool := decide (tag v = i ∧ due v ≤ d)
def Fits (jobs : List V) : Prop :=
  ∀ i d, (jobs.filter (eligible tag due i d)).length ≤ (pool i d).length

theorem allocate
    (fresh : ∀ i d, (pool i d).Nodup)
    (separate : ∀ i j d e z, z ∈ pool i d → z ∈ pool j e → i = j)
    (jobs : List V) (distinct : jobs.Nodup)
    (ordered : jobs.Pairwise (fun x y => due y ≤ due x)) (fit : Fits tag due pool jobs) :
    ∃ f : V → V, Function.Injective f ∧ Function.Surjective f ∧
      ∀ x ∈ jobs, f x ∈ pool (tag x) (due x) := by
  induction jobs with
  | nil => exact ⟨id,fun _ _ h => h,fun x => ⟨x,rfl⟩,by simp⟩
  | cons x xs ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨earlier,ord⟩ := List.pairwise_cons.mp ordered
    have tail : Fits tag due pool xs := by
      intro i d
      have h := fit i d
      rw [List.filter_cons] at h
      split at h
      · simp only [List.length_cons] at h; omega
      · exact h
    obtain ⟨f,inj,sur,ok⟩ := ih nd ord tail
    have spare : ∃ z ∈ pool (tag x) (due x), ∀ y ∈ xs, f y ≠ z := by
      apply Classical.byContradiction
      intro no
      have sub : pool (tag x) (due x) ⊆
          (xs.filter (eligible tag due (tag x) (due x))).map f := by
        intro z hz
        apply Classical.byContradiction
        intro absent
        apply no
        refine ⟨z,hz,?_⟩
        intro y hy eq
        apply absent
        have hy' := ok y hy
        rw [eq] at hy'
        have t := separate _ _ _ _ _ hy' hz
        exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,by simp [eligible,t,earlier y hy]⟩,eq⟩
      have le := (fresh _ _).length_le_of_subset sub
      rw [List.length_map] at le
      have h := fit (tag x) (due x)
      rw [List.filter_cons_of_pos (by simp [eligible]),List.length_cons] at h
      omega
    obtain ⟨z,hz,free⟩ := spare
    refine ⟨fun u => swap (f x) z (f u),?_,?_,?_⟩
    · intro u v he
      apply inj
      have := congrArg (swap (f x) z) he
      simpa only [undo] using this
    · intro w
      obtain ⟨u,hu⟩ := sur (swap (f x) z w)
      exact ⟨u,by simp only [hu,undo]⟩
    · intro y hy
      rcases List.mem_cons.mp hy with e | h
      · subst y; simpa [swap] using hz
      · have e : f y ≠ f x := fun he => hne (inj he ▸ h)
        simpa [swap,e,free y h] using ok y h

omit [DecidableEq V] in
theorem map_unique (f : V → V) (inj : Function.Injective f) (xs : List V)
    (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd⟩
    intro e
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp e
    exact ne (inj eq ▸ hy)

omit [DecidableEq V] in
theorem necessary (nested : ∀ i d e, d ≤ e → pool i d ⊆ pool i e)
    (jobs : List V) (nd : jobs.Nodup) (f : V → V) (inj : Function.Injective f)
    (ok : ∀ x ∈ jobs, f x ∈ pool (tag x) (due x)) : Fits tag due pool jobs := by
  intro i d
  have h := map_unique f inj _ (nd.sublist (List.filter_sublist (p:=eligible tag due i d) (l:=jobs)))
  rw [← List.length_map (f:=f)]
  apply h.length_le_of_subset
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hx0,hb⟩ := List.mem_filter.mp hx
  obtain ⟨eq,le⟩ := of_decide_eq_true hb
  subst i
  exact nested _ _ _ le (ok x hx0)

#print axioms allocate
#print axioms necessary
end Deadline
