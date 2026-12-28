import Mathlib.Tactic
namespace GSD07.Spike
def F (n : ℕ) (d : ℝ) (j : ℕ) := if j=n then d else 0

/-- Includes arbitrary historical sunk grade; equality of state is not assumed
to imply equality of total cost. Compare a common sufficiently long continuation
before using the suffix that witnesses a spike. -/
theorem states_injective {Q : Type} (n : ℕ) {d : ℝ} (hd : 0 < d)
    (state : ℕ → Q) (sunk : ℕ → ℝ) (remaining : Q → ℕ → ℝ)
    (correct : ∀ i k, F n d (i+k) = sunk i + remaining (state i) k) :
    Function.Injective (fun i : Fin (n+2) => state i.val) := by
  intro i j eq
  change state i.val=state j.val at eq
  have ti := correct i.val (n+1)
  have tj := correct j.val (n+1)
  rw [eq] at ti
  simp only [F, if_neg (show i.val+(n+1)≠n by omega)] at ti
  simp only [F, if_neg (show j.val+(n+1)≠n by omega)] at tj
  have cost : sunk i.val=sunk j.val := by linarith
  have same (k : ℕ) : F n d (i.val+k) = F n d (j.val+k) := by
    rw [correct,correct,eq,cost]
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hh := same (n-i.val)
    rw [F, if_pos (by omega), F, if_neg (by omega)] at hh; linarith
  · have hh := same (n-j.val)
    rw [F, if_neg (by omega), F, if_pos (by omega)] at hh; linarith

theorem lower_bound {Q : Type} [Fintype Q] (n : ℕ) {d : ℝ} (hd : 0<d)
    (s : ℕ → Q) (a : ℕ → ℝ) (v : Q → ℕ → ℝ)
    (h : ∀ i k, F n d (i+k) = a i + v (s i) k) : n+2 ≤ Fintype.card Q := by
  simpa using Fintype.card_le_of_injective _ (states_injective n hd s a v h)

def encode (n i : ℕ) : Fin (n+2) := ⟨min i (n+1), by omega⟩
def step (n : ℕ) (q : Fin (n+2)) := encode n (q.val+1)

theorem realizes (n i : ℕ) (d : ℝ) :
    step n (encode n i) = encode n (i+1) ∧ F n d (encode n i).val = F n d i := by
  constructor
  · apply Fin.ext; simp only [step, encode]; omega
  · simp only [F,encode]; split_ifs <;> first | rfl | omega

end GSD07.Spike
