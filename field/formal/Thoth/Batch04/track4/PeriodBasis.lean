import Lean
/- C037 §3, first ("DFA compact") family. A literal basis is not a succinct
   formula denoting that basis. This formalizes the irreducibles and the
   lower-bound injection for every exact append-compatible online observer. -/
namespace CSC04.PeriodBasis
abbrev Word := List Bool
def InLanguage (d : Nat) (w : Word) := d ∣ w.length
def Atom (d : Nat) (w : Word) :=
  InLanguage d w ∧ 0 < w.length ∧
  ¬ ∃ a b : Word, 0 < a.length ∧ 0 < b.length ∧ InLanguage d a ∧
     InLanguage d b ∧ a ++ b = w
theorem atom_iff_length (d : Nat) (hd : 0 < d) (w : Word) :
    Atom d w ↔ w.length = d := by
  constructor
  · rintro ⟨hw,hn,hi⟩
    have hle := Nat.le_of_dvd hn hw
    apply Classical.byContradiction
    intro hne
    have hs := List.take_append_drop d w
    have hl := congrArg List.length hs
    rw [List.length_append, List.length_drop] at hl
    have front : (List.take d w).length = d := by omega
    have back : InLanguage d (List.drop d w) := by
      unfold InLanguage
      rw [List.length_drop]
      apply (Nat.dvd_add_iff_left (Nat.dvd_refl d)).mpr
      have hh : w.length - d + d = w.length := by omega
      rwa [hh]
    exact hi ⟨_,_, by omega, by rw [List.length_drop]; omega,
      by unfold InLanguage; rw [front]; exact Nat.dvd_refl d, back, hs⟩
  · intro hw
    refine ⟨by unfold InLanguage; rw [hw]; exact Nat.dvd_refl d, by omega, ?_⟩
    rintro ⟨a,b,ha,hb,hda,_,hab⟩
    have l1 := Nat.le_of_dvd ha hda
    have hl := congrArg List.length hab
    rw [List.length_append,hw] at hl
    omega
def zeros (i : Nat) : Word := List.replicate i false
theorem separates_residues (i j d : Nat) (hij : i < j) (hjd : j < d) :
    ¬ InLanguage d (zeros i ++ zeros (d-j)) ∧ InLanguage d (zeros j ++ zeros (d-j)) := by
  simp only [InLanguage, zeros, List.length_append, List.length_replicate]
  constructor
  · intro h
    have hp : 0 < i + (d-j) := by omega
    have := Nat.le_of_dvd hp h
    omega
  · have h : j + (d-j) = d := by omega
    rw [h]; exact Nat.dvd_refl d
theorem exact_observer_injective {S : Type} (d : Nat) (encode : Word → S)
    (future : S → Word → Prop)
    (correct : ∀ w v, future (encode w) v ↔ InLanguage d (w ++ v)) :
    ∀ i j : Fin d, encode (zeros i.val) = encode (zeros j.val) → i = j := by
  intro i j h
  have distinguish : ∀ a b : Fin d, a.val < b.val → encode (zeros a.val) ≠ encode (zeros b.val) := by
    intro a b hab he
    obtain ⟨no,yes⟩ := separates_residues _ _ _ hab b.isLt
    have hby := (correct _ _).mpr yes
    rw [← he] at hby
    exact no ((correct _ _).mp hby)
  apply Fin.ext
  apply Classical.byContradiction; intro hne
  by_cases lt : i.val < j.val
  · exact distinguish i j lt h
  · exact distinguish j i (by omega) h.symm
end CSC04.PeriodBasis
