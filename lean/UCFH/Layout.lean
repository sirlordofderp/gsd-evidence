import Std

/- Local support pruning for unknown row and column incidence. A layout
is represented on opaque names X by a coordinate system with witnesses
for every pair of coordinates and no duplicate positions. -/
namespace UCFH.Layout

variable {X R C : Type}

structure Grid (X R C : Type) where
  row : X → R
  col : X → C
  onto : ∀ r c, ∃ x, row x = r ∧ col x = c
  unique : ∀ x y, row x = row y → col x = col y → x = y

abbrev Line (X : Type) := X → Prop
abbrev Family (X : Type) := Line X → Prop

def real (g : Grid X R C) (l : Line X) : Prop :=
  (∃ r, l = fun p => g.row p = r) ∨ (∃ c, l = fun p => g.col p = c)

def disjoint (l k : Line X) := ∀ p, l p → k p → False

def crosses (l k : Line X) :=
  ∃ p, l p ∧ k p ∧ ∀ q, l q → k q → q = p

def keep (f : Family X) (l : Line X) : Prop :=
  f l ∧ ∀ x, (l x ∨ ∃ k, f k ∧ k x ∧ disjoint l k) ∧
                (∃ k, f k ∧ k x ∧ crosses l k)

def rounds (f : Family X) : Nat → Family X
  | 0 => f
  | n+1 => keep (rounds f n)

variable (g : Grid X R C) (f : Family X)

theorem sound_step (valid : ∀ l, real g l → f l) (l : Line X) (hl : real g l) :
    keep f l := by
  refine ⟨valid l hl, ?_⟩
  intro x
  have row : f (fun p => g.row p = g.row x) := valid _ (Or.inl ⟨_,rfl⟩)
  have col : f (fun p => g.col p = g.col x) := valid _ (Or.inr ⟨_,rfl⟩)
  rcases hl with ⟨r,rfl⟩|⟨c,rfl⟩
  · constructor
    · by_cases h : g.row x = r
      · exact Or.inl h
      · exact Or.inr ⟨_,row,rfl,fun _ a b => h (b.symm.trans a)⟩
    · obtain ⟨p,rp,cp⟩ := g.onto r (g.col x)
      exact ⟨_,col,rfl,p,rp,cp,fun q a b =>
        g.unique q p (a.trans rp.symm) (b.trans cp.symm)⟩
  · constructor
    · by_cases h : g.col x = c
      · exact Or.inl h
      · exact Or.inr ⟨_,col,rfl,fun _ a b => h (b.symm.trans a)⟩
    · obtain ⟨p,rp,cp⟩ := g.onto (g.row x) c
      exact ⟨_,row,rfl,p,cp,rp,fun q a b =>
        g.unique q p (b.trans rp.symm) (a.trans cp.symm)⟩

theorem sound (valid : ∀ l, real g l → f l) (n : Nat) :
    ∀ l, real g l → rounds f n l := by
  induction n with
  | zero => exact valid
  | succ n ih => exact sound_step g (rounds f n) ih

/-- Given a list of the distinct true lines, a matching upper bound
on survivor count proves that the list of survivors is exact. -/
theorem certificate (valid : ∀ l, real g l → f l) (n : Nat)
    (truth output : List (Line X)) (distinct : truth.Nodup)
    (gridList : ∀ l, l ∈ truth ↔ real g l)
    (result : ∀ l, l ∈ output ↔ rounds f n l)
    (small : output.length ≤ truth.length) :
    ∀ l, l ∈ output ↔ real g l := by
  have sub : truth ⊆ output :=
    fun {l} h => (result l).2 (sound g f valid n l ((gridList l).1 h))
  intro l
  refine ⟨fun h => ?_, fun h => sub ((gridList l).2 h)⟩
  by_cases mem : l ∈ truth
  · exact (gridList l).1 mem
  have nd : (l :: truth).Nodup := List.nodup_cons.mpr ⟨mem, distinct⟩
  have bigger : l :: truth ⊆ output := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hin
    · exact h
    · exact sub hin
  have impossible := nd.length_le_of_subset bigger
  simp only [List.length_cons] at impossible
  omega

end UCFH.Layout
