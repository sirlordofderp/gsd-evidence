import Lean

namespace CSC13.SharedLawReceipts

variable {Law Pixel Row Bit Probe : Type}
variable (allowed : Law → Pixel → Row → Prop)
variable (render : Law → Pixel → Row → Probe → Bit)

-- A concrete assignment has one law for the entire image, with independent rows.
def Local (g : Law) (history : List (Probe × (Pixel → Bit))) (p : Pixel) (r : Row) : Prop :=
  allowed g p r ∧ ∀ e ∈ history, render g p r e.1 = e.2 p

theorem extend_local (g : Law) (h : List (Probe × (Pixel → Bit))) (w : Probe)
    (y : Pixel → Bit) (p : Pixel) (r : Row) :
    Local allowed render g ((w,y)::h) p r ↔
      Local allowed render g h p r ∧ render g p r w = y p := by
  constructor
  · intro ⟨a,b⟩
    exact ⟨⟨a, fun e he => b e (List.mem_cons_of_mem _ he)⟩, b (w,y) (by simp)⟩
  · intro ⟨⟨a,b⟩,c⟩
    refine ⟨a, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e; exact c
    · exact b _ he

theorem full_image_iff (h : List (Probe × (Pixel → Bit))) (w : Probe) (y : Pixel → Bit) :
    (∃ (g : Law) (rows : Pixel → Row), ∀ p, Local allowed render g h p (rows p) ∧
        render g p (rows p) w = y p) ↔
    (∃ g : Law, ∀ p, ∃ r : Row, Local allowed render g h p r ∧ render g p r w = y p) := by
  constructor
  · intro ⟨g,s,hs⟩
    exact ⟨g,fun p => ⟨s p,hs p⟩⟩
  · intro ⟨g,hg⟩
    exact ⟨g,fun p => Classical.choose (hg p),fun p => Classical.choose_spec (hg p)⟩

theorem mixed_laws_not_one : (∀ p : Bool, ∃ g : Bool, g = p) ∧
    ¬(∃ g : Bool, ∀ p : Bool, g = p) := by
  constructor
  · exact fun p => ⟨p,rfl⟩
  · intro ⟨g,h⟩
    exact Bool.noConfusion ((h false).symm.trans (h true))

end CSC13.SharedLawReceipts
