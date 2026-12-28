import Lean
/- CSC-001 C039 D4 FOUNDATIONS.md §§1–2: Exact attainable extremes of an
independently optional post-retirement catalogue, and generator-redundancy
criterion for whole-language agreement. Alphabet/words and intervention fixed.
No assertion that the independence premise follows from observations. -/
namespace Thoth.C039

variable {A : Type}
abbrev Dict (A : Type) := List A → Prop
inductive Star (D : Dict A) : List A → Prop where
  | empty : Star D []
  | cons {u w} : D u → Star D w → Star D (u ++ w)

theorem generator {D : Dict A} {w} (h : D w) : Star D w := by
  simpa using (Star.cons h Star.empty)

theorem append {D : Dict A} {u v} (hu : Star D u) (hv : Star D v) :
    Star D (u++v) := by
  induction hu with
  | empty => exact hv
  | cons h _ ih => simpa [List.append_assoc] using (Star.cons h ih)

theorem transport {D E : Dict A} (all : ∀ w, D w → Star E w)
    {w} (h : Star D w) : Star E w := by
  induction h with
  | empty => exact .empty
  | cons hd _ ih => exact append (all _ hd) ih

theorem inclusion_iff_generators (D E : Dict A) :
    (∀ w, Star D w → Star E w) ↔ (∀ w, D w → Star E w) :=
  ⟨fun incl w hd => incl w (generator hd), fun all _ h => transport all h⟩

/-- Eligible post-retirement choices: all base items remain; only base or
optional items can occur. In particular the two endpoint catalogues are legal. -/
def legal (B U D : Dict A) := (∀ w, B w → D w) ∧ (∀ w, D w → B w ∨ U w)
def upper (B U : Dict A) : Dict A := fun w => B w ∨ U w

theorem lower_legal (B U : Dict A) : legal B U B :=
  ⟨fun _ h => h, fun _ h => Or.inl h⟩

theorem upper_legal (B U : Dict A) : legal B U (upper B U) :=
  ⟨fun _ h => Or.inl h, fun _ h => h⟩

theorem certain_yes_iff (B U : Dict A) (w : List A) :
    (∀ D, legal B U D → Star D w) ↔ Star B w :=
  ⟨fun all => all _ (lower_legal _ _),
   fun hb _ hD => transport (fun u h => generator (hD.1 u h)) hb⟩

theorem certain_no_iff (B U : Dict A) (w : List A) :
    (∀ D, legal B U D → ¬ Star D w) ↔ ¬ Star (upper B U) w :=
  ⟨fun all => all _ (upper_legal _ _),
   fun hn _ hD hd => hn (transport (fun u h => generator (hD.2 u h)) hd)⟩

theorem language_determined_iff (B U : Dict A) :
    (∀ D E, legal B U D → legal B U E → ∀ w, Star D w ↔ Star E w) ↔
    (∀ w, U w → Star B w) := by
  constructor
  · intro equal w hu
    exact (equal _ _ (upper_legal B U) (lower_legal B U) w).mp
      (generator (D := upper B U) (Or.inr hu))
  · intro redundant D E hD hE w
    have toBase (X : Dict A) (hX : legal B U X) (z : List A)
        (hz : Star X z) : Star B z :=
      transport (fun u h => (hX.2 u h).elim generator (redundant u)) hz
    exact ⟨fun hd => ((certain_yes_iff B U w).mpr (toBase D hD w hd)) _ hE,
           fun he => ((certain_yes_iff B U w).mpr (toBase E hE w he)) _ hD⟩

#print axioms Thoth.C039.generator
#print axioms Thoth.C039.append
#print axioms Thoth.C039.transport
#print axioms Thoth.C039.inclusion_iff_generators
#print axioms Thoth.C039.lower_legal
#print axioms Thoth.C039.upper_legal
#print axioms Thoth.C039.certain_yes_iff
#print axioms Thoth.C039.certain_no_iff
#print axioms Thoth.C039.language_determined_iff
end Thoth.C039
