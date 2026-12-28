import Mathlib.Tactic

namespace GSD7.Gauge
variable {V G : Type} {E : V → V → Type} [Group G]
inductive Walk (E : V → V → Type) : V → V → Type where
| nil (x : V) : Walk E x x
| snoc {i j k} : Walk E i j → E j k → Walk E i k

def join {i j : V} (p : Walk E i j) {k : V} : Walk E j k → Walk E i k
| .nil _ => p
| .snoc q e => .snoc (join p q) e

def gain (w : ∀ {i j}, E i j → G) : ∀ {i j}, Walk E i j → G
| _,_,.nil _ => 1
| _,_,.snoc p e => gain w p * w e

theorem gain_join (w : ∀ {i j}, E i j → G) {i j k} (p : Walk E i j) (q : Walk E j k) :
    gain w (join p q) = gain w p * gain w q := by
  induction q with
  | nil => simp [join,gain]
  | snoc _ _ ih => simp [join,gain,ih,mul_assoc]

theorem pinned_potential (w : ∀ {i j}, E i j → G) (r : V)
    (connected : ∀ i j, Nonempty (Walk E i j)) :
    (∀ p : Walk E r r, gain w p = 1) ↔
    ∃! v : V → G, v r = 1 ∧ ∀ (i j) (e : E i j), v i * w e = v j := by
  classical
  have telescope (v : V → G) (hv : ∀ (i j) (e : E i j), v i * w e = v j)
      {i j} (p : Walk E i j) : v i * gain w p = v j := by
    induction p with
    | nil => simp [gain]
    | snoc p e ih => rw [gain,←mul_assoc,ih,hv]
  constructor
  · intro closed
    let path (i : V) : Walk E r i := (connected r i).some
    let v (i : V) := gain w (path i)
    have single {i : V} (p q : Walk E r i) : gain w p = gain w q := by
      let back := (connected i r).some
      apply mul_right_cancel (b:=gain w back)
      rw [←gain_join,←gain_join,closed,closed]
    refine ⟨v,⟨closed _,?_⟩,?_⟩
    · intro i j e
      simpa only [gain, v] using single (.snoc (path i) e) (path j)
    · rintro f ⟨hr,hf⟩
      funext i
      simpa [hr,v] using (telescope f hf (path i)).symm
  · rintro ⟨v,⟨hr,hv⟩,_⟩ p
    simpa [hr] using telescope v hv p

section Comparison
variable {C : Type} [CommGroup C]
private theorem ratio_gain (w u : ∀ {i j}, E i j → C) {i j} (p : Walk E i j) :
    gain (fun e => u e / w e) p = gain u p / gain w p := by
  induction p with
  | nil => simp [gain]
  | snoc p e ih => simp only [gain,ih]; exact div_mul_div_comm _ _ _ _

theorem return_equal_iff (w u : ∀ {i j}, E i j → C) (r : V)
    (connected : ∀ i j, Nonempty (Walk E i j)) :
    (∀ p : Walk E r r, gain u p = gain w p) ↔
    ∃! v : V → C, v r = 1 ∧ ∀ (i j) (e : E i j), v i * (u e / w e) = v j := by
  rw [←pinned_potential (fun e => u e / w e) r connected]
  simp only [ratio_gain, div_eq_one]
end Comparison
end GSD7.Gauge
