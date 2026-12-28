import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! C74/G3. Leaves of the full binary tree are bit paths. Before the
late query one can observe only an initial segment. A query supplies the
true path down to an admitted level, but not the next bit at that level. -/
namespace GSD.B19.PrefixReadDepth

abbrev Leaf (d : ℕ) := Fin d → Bool
abbrev View (d h : ℕ) := {i : Fin d // i.val < h} → Bool

def view {d : ℕ} (h : ℕ) (x : Leaf d) : View d h := fun i => x i.val

/-- The retained record may be an arbitrary type and encoding. Its only
acquisition restriction is that identical read prefixes yield equal records. -/
def Feasible {d : ℕ} (J : Finset (Fin d)) (h : ℕ) : Prop :=
  ∃ (R : Type) (save : Leaf d → R)
      (answer : (j : ↥J) → R → View d j.val.val → Bool),
    (∀ x y, view h x = view h y → save x = save y) ∧
    ∀ (x : Leaf d) (j : ↥J), answer j (save x) (view j.val.val x) = x j.val

theorem flip_view {d n : ℕ} (j : Fin d) (hn : n ≤ j.val) :
    view n (fun _ : Fin d => false) = view n (fun i : Fin d => decide (i = j)) := by
  funext i
  have hi : i.val ≠ j := by
    intro e
    have hij := i.property
    rw [e] at hij
    omega
  simp [view, hi]

/-- Necessity holds even when the decoder sees the entire actual query prefix.
Sufficiency uses just the selected bit tuple as the retained record. -/
theorem feasible_iff {d : ℕ} (J : Finset (Fin d)) (h : ℕ) :
    Feasible J h ↔ ∀ j ∈ J, j.val < h := by
  constructor
  · rintro ⟨R,save,answer,stable,right⟩ j hj
    by_contra! hn
    let a : Leaf d := fun _ => false
    let b : Leaf d := fun i => decide (i = j)
    let t : ↥J := ⟨j,hj⟩
    have hs : save a = save b := stable a b (flip_view j hn)
    have hv : view j.val a = view j.val b := flip_view j le_rfl
    have h0 := right a t
    have h1 := right b t
    change answer t (save a) (view j.val a) = false at h0
    rw [hs,hv,h1] at h0
    simp [b,t] at h0
  · intro H
    refine ⟨(↥J → Bool), (fun x j => x j.val), (fun j bits _ => bits j), ?_, fun _ _ => rfl⟩
    intro a b hv
    funext j
    exact congrFun hv ⟨j.val,H j.val j.property⟩

/-- Exact sharp worst-case depth, including zero for the empty menu. -/
theorem worst_case_depth {d : ℕ} (J : Finset (Fin d)) (h : ℕ) :
    Feasible J h ↔ J.sup (fun j => j.val + 1) ≤ h := by
  rw [feasible_iff, Finset.sup_le_iff]
  simp only [Nat.lt_iff_add_one_le]


/-- Complete a selected tuple by setting every unselected level to zero. -/
def complete {d : ℕ} (J : Finset (Fin d)) (u : ↥J → Bool) : Leaf d :=
  fun i => if hi : i ∈ J then u ⟨i,hi⟩ else false

/-- Any record that answers the late queries, even without a read cap,
must distinguish the full cube of completed selected-bit tuples. -/
theorem selected_tuple_injective {d : ℕ} (J : Finset (Fin d)) {R : Type}
    (save : Leaf d → R) (answer : (j : ↥J) → R → View d j.val.val → Bool)
    (right : ∀ (x : Leaf d) (j : ↥J), answer j (save x) (view j.val.val x) = x j.val) :
    Function.Injective (fun u : ↥J → Bool => save (complete J u)) := by
  classical
  intro u v hs
  by_contra hne
  have hdiff : ∃ k : ℕ, ∃ j : ↥J, j.val.val = k ∧ u j ≠ v j := by
    obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := Function.ne_iff.mp hne
    exact ⟨_,j,rfl,hj⟩
  obtain ⟨j,hk,hn⟩ := Nat.find_spec hdiff
  have hp : view j.val.val (complete J u) = view j.val.val (complete J v) := by
    funext i
    by_cases hi : i.val ∈ J
    · have he : u ⟨i.val,hi⟩ = v ⟨i.val,hi⟩ := by
        by_contra hn'
        have hlt : i.val.val < Nat.find hdiff := hk ▸ i.property
        exact (Nat.not_le_of_gt hlt) (Nat.find_min' hdiff ⟨⟨i.val,hi⟩,rfl,hn'⟩)
      simpa [view,complete,hi] using he
    · simp [view,complete,hi]
  change save (complete J u) = save (complete J v) at hs
  have ha := right (complete J u) j
  rw [hs,hp,right] at ha
  exact hn (by simpa [complete,j.property] using ha.symm)

/-- In particular a finite exact record has at least one distinct value per
selected-bit tuple; the tuple record in feasible_iff realizes this count. -/
theorem record_alphabet_bound {d : ℕ} (J : Finset (Fin d)) {R : Type} [Fintype R]
    (save : Leaf d → R) (answer : (j : ↥J) → R → View d j.val.val → Bool)
    (right : ∀ (x : Leaf d) (j : ↥J), answer j (save x) (view j.val.val x) = x j.val) :
    2 ^ J.card ≤ Fintype.card R := by
  have h := Fintype.card_le_of_injective _ (selected_tuple_injective J save answer right)
  simpa using h

end GSD.B19.PrefixReadDepth
