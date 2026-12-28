import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace UCFH.GraphEmbedding

variable {X C : Type*} [DecidableEq X]

abbrev Edge (adj : X → X → Prop) := {p : X × X // adj p.1 p.2}

def obs (adj : X → X → Prop) (x : X) (q : Edge adj) : ℚ :=
  if x = q.val.1 then 0 else if x = q.val.2 then 2 else 1

def Colorable (adj : X → X → Prop) (encode : X → C) : Prop :=
  ∀ x y, adj x y → encode x ≠ encode y

def Feasible (adj : X → X → Prop) (encode : X → C) : Prop :=
  ∃ decode : C → Edge adj → ℚ, ∀ x q, |decode (encode x) q - obs adj x q| ≤ 1/2

theorem feasible_to_colorable (adj : X → X → Prop) (loopless : ∀ x, ¬adj x x)
    (encode : X → C) (h : Feasible adj encode) : Colorable adj encode := by
  obtain ⟨d,hd⟩ := h
  intro x y hxy he
  have hn : y ≠ x := by
    intro e
    exact loopless x (e ▸ hxy)
  let q : Edge adj := ⟨(x,y),hxy⟩
  have h₀ : obs adj x q = 0 := by simp [obs,q]
  have h₂ : obs adj y q = 2 := by simp [obs,q,hn]
  have ha := abs_le.mp (hd x q)
  have hb := abs_le.mp (hd y q)
  rw [h₀,he] at ha
  rw [h₂] at hb
  linarith [ha.2,hb.1]

theorem colorable_to_feasible (adj : X → X → Prop) (loopless : ∀ x, ¬adj x x)
    (encode : X → C) (h : Colorable adj encode) : Feasible adj encode := by
  classical
  let d (c : C) (q : Edge adj) : ℚ :=
    if c = encode q.val.1 then 1/2 else if c = encode q.val.2 then 3/2 else 1
  refine ⟨d,?_⟩
  intro x q
  have hc : encode q.val.1 ≠ encode q.val.2 := h _ _ q.property
  by_cases h₁ : x = q.val.1
  · have ho : obs adj x q = 0 := by simp [obs,h₁]
    have hd : d (encode x) q = 1/2 := by simp [d,h₁]
    rw [ho,hd]
    norm_num [abs_le]
  · by_cases h₂ : x = q.val.2
    · have ho : obs adj x q = 2 := by
        have distinct : q.val.2 ≠ q.val.1 := by
          intro eq
          exact loopless _ (eq ▸ q.property)
        simp [obs, h₂, distinct]
      have hd : d (encode x) q = 3/2 := by simp [d,h₂,Ne.symm hc]
      rw [ho,hd]
      norm_num [abs_le]
    · have ho : obs adj x q = 1 := by simp only [obs, if_neg h₁, if_neg h₂]
      rw [ho]
      by_cases hL : encode x = encode q.val.1
      · have hd : d (encode x) q = 1/2 := by simp [d,hL]
        rw [hd]
        norm_num [abs_le]
      · by_cases hR : encode x = encode q.val.2
        · have hd : d (encode x) q = 3/2 := by simp only [d, if_neg hL, if_pos hR]
          rw [hd]
          norm_num [abs_le]
        · have hd : d (encode x) q = 1 := by simp only [d, if_neg hL, if_neg hR]
          rw [hd]
          norm_num [abs_le]

theorem feasible_iff_colorable (adj : X → X → Prop) (loopless : ∀ x, ¬adj x x)
    (encode : X → C) : Feasible adj encode ↔ Colorable adj encode :=
  ⟨feasible_to_colorable adj loopless encode, colorable_to_feasible adj loopless encode⟩

theorem k_alphabet_iff_k_colorable (adj : X → X → Prop) (loopless : ∀ x, ¬adj x x)
    (k : ℕ) : (∃ encode : X → Fin k, Feasible adj encode) ↔
      (∃ encode : X → Fin k, Colorable adj encode) := by
  constructor
  · rintro ⟨enc,h⟩
    exact ⟨enc,(feasible_iff_colorable adj loopless enc).mp h⟩
  · rintro ⟨enc,h⟩
    exact ⟨enc,(feasible_iff_colorable adj loopless enc).mpr h⟩

theorem clique_alphabet_lower [Fintype C] (adj : X → X → Prop) (loopless : ∀ x, ¬adj x x)
    (encode : X → C) (ok : Feasible adj encode) {k : ℕ} (vertices : Fin k → X)
    (clique : ∀ i j, i ≠ j → adj (vertices i) (vertices j)) : k ≤ Fintype.card C := by
  have h := feasible_to_colorable adj loopless encode ok
  have hi : Function.Injective (fun i => encode (vertices i)) := by
    intro i j he
    by_contra hij
    exact h _ _ (clique i j hij) he
  simpa using Fintype.card_le_of_injective _ hi

#print axioms feasible_to_colorable
#print axioms colorable_to_feasible
#print axioms feasible_iff_colorable
#print axioms k_alphabet_iff_k_colorable
#print axioms clique_alphabet_lower

end UCFH.GraphEmbedding
