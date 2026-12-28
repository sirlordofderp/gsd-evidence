import Std

namespace UCFH.Latin

variable {R C A : Type}

structure Square (R C A : Type) where
  cell : R → C → A
  rowHit : ∀ r a, ∃ c, cell r c = a
  colHit : ∀ c a, ∃ r, cell r c = a
  rowOne : ∀ r c d, cell r c = cell r d → c = d
  colOne : ∀ c r s, cell r c = cell s c → r = s

/-- A permutation changed in at most two positions must swap their values. -/
theorem swap {I : Type} (f g : I → A)
    (hit : ∀ a, ∃ i, f i = a) (one : ∀ i j, g i = g j → i = j)
    (i j : I) (diff : f i ≠ g i)
    (few : ∀ k, f k ≠ g k → k = i ∨ k = j) : g i = f j := by
  obtain ⟨k,hk⟩ := hit (g i)
  have other : k ≠ i := by rintro rfl; exact diff hk
  have dk : f k ≠ g k := fun eq => other (one k i (eq.symm.trans hk))
  rcases few k dk with eq|eq
  · exact (other eq).elim
  · exact hk.symm.trans (congrArg f eq)

variable (L M : Square R C A)
/-- Adjacency with no third disagreement on that line. -/
def Adj (p q : R × C) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ∀ c, L.cell p.1 c ≠ M.cell p.1 c → c=p.2 ∨ c=q.2) ∨
  (p.2 = q.2 ∧ p.1 ≠ q.1 ∧ ∀ r, L.cell r p.2 ≠ M.cell r p.2 → r=p.1 ∨ r=q.1)

inductive Path (p : R × C) : R × C → Prop where
  | start : Path p p
  | next {q t} : Path p q → Adj L M q t → Path p t

theorem across (p q : R × C) (step : Adj L M p q)
    (diff : L.cell p.1 p.2 ≠ M.cell p.1 p.2) :
    M.cell p.1 p.2 = L.cell q.1 q.2 := by
  rcases step with ⟨r,ne,h⟩|⟨c,ne,h⟩
  · rw [← r]
    exact swap (L.cell p.1) (M.cell p.1) (L.rowHit _) (M.rowOne _) _ _ diff h
  · rw [← c]
    exact swap (fun r => L.cell r p.2) (fun r => M.cell r p.2)
      (L.colHit _) (M.colOne _) _ _ diff h

theorem reverseAdj (p q : R × C) (step : Adj L M p q) : Adj M L p q := by
  rcases step with ⟨r,ne,h⟩|⟨c,ne,h⟩
  · exact Or.inl ⟨r,ne,fun k d => h k (Ne.symm d)⟩
  · exact Or.inr ⟨c,ne,fun k d => h k (Ne.symm d)⟩

/-- A pair of distinct values propagates along a path of two-hole lines. -/
theorem propagate (p q : R × C) (path : Path L M p q) (a b : A) (ab : a ≠ b)
    (start : L.cell p.1 p.2 = a ∧ M.cell p.1 p.2 = b) :
    (L.cell q.1 q.2 = a ∧ M.cell q.1 q.2 = b) ∨
    (L.cell q.1 q.2 = b ∧ M.cell q.1 q.2 = a) := by
  induction path with
  | start => exact Or.inl start
  | @next s t _ step ih =>
    have d : L.cell s.1 s.2 ≠ M.cell s.1 s.2 := by
      rcases ih with ⟨x,y⟩|⟨x,y⟩
      · rw [x,y]; exact ab
      · rw [x,y]; exact Ne.symm ab
    rw [← across L M s t step d, ← across M L s t (reverseAdj L M s t step) (Ne.symm d)]
    rcases ih with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inr ⟨y,x⟩
    · exact Or.inl ⟨y,x⟩

/-- If the tables agree on one row, a connected difference propagated
along two-hole lines cannot cover every column except possibly one. -/
theorem almostSpanning (r₀ : R) (c₀ : C) (p : R × C)
    (fixedRow : ∀ c, L.cell r₀ c = M.cell r₀ c)
    (covers : ∀ c, c ≠ c₀ → ∃ r, Path L M p (r,c)) :
    L.cell p.1 p.2 = M.cell p.1 p.2 := by
  by_cases eq : L.cell p.1 p.2 = M.cell p.1 p.2
  · exact eq
  exfalso
  have outside (x : A) (hx : x = L.cell p.1 p.2 ∨ x = M.cell p.1 p.2) :
      L.cell r₀ c₀ = x := by
    obtain ⟨c,hc⟩ := L.rowHit r₀ x
    by_cases ce : c = c₀
    · exact ce ▸ hc
    obtain ⟨r,path⟩ := covers c ce
    have pair := propagate L M p (r,c) path _ _ eq ⟨rfl,rfl⟩
    have distinct : r₀ ≠ r := by
      intro re
      have same : L.cell r c = M.cell r c := re ▸ fixedRow c
      rcases pair with ⟨u,v⟩|⟨u,v⟩
      · exact eq (u.symm.trans (same.trans v))
      · exact eq (v.symm.trans (same.symm.trans u))
    have hM := (fixedRow c).symm.trans hc
    exfalso
    apply distinct
    rcases pair with ⟨u,v⟩|⟨u,v⟩ <;> rcases hx with hx|hx
    · exact L.colOne c _ _ (hc.trans (hx.trans u.symm))
    · exact M.colOne c _ _ (hM.trans (hx.trans v.symm))
    · exact M.colOne c _ _ (hM.trans (hx.trans v.symm))
    · exact L.colOne c _ _ (hc.trans (hx.trans u.symm))
  exact eq ((outside _ (Or.inl rfl)).symm.trans (outside _ (Or.inr rfl)))

end UCFH.Latin
