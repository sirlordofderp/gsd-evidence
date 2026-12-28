import Lean

namespace Fallback.MixedPorts

-- false = A-only; true = atomic A-and-B. Refusal leaves the state fixed.
def good (a b : Nat) (joint : Bool) : Bool :=
  decide (0 < a ∧ (joint = false ∨ 0 < b))

def trace (a b : Nat) : List Bool → List Bool
  | [] => []
  | q :: qs =>
    let ok := good a b q
    ok :: (if ok then trace (a-1) (if q then b-1 else b) qs else trace a b qs)

def key (h a b : Nat) := (min a h, min b (min a h))

def Agree (h a b c d : Nat) : Prop :=
  ∀ qs : List Bool, qs.length ≤ h → trace a b qs = trace c d qs

private theorem key_go (h a b c d : Nat) (e : key (h+1) a b = key (h+1) c d)
    (q : Bool) :
    good a b q = good c d q ∧
    (good a b q = true → key h (a-1) (if q then b-1 else b) =
       key h (c-1) (if q then d-1 else d)) ∧
    key h a b = key h c d := by
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  change min a (h+1) = min c (h+1) at x
  change min b (min a (h+1)) = min d (min c (h+1)) at y
  have okAt (i j : Nat) :
      good i j q = good (min i (h+1)) (min j (min i (h+1))) q := by
    clear e x y
    by_cases ha : 0 < i <;> by_cases hb : 0 < j <;> cases q <;> simp [good,ha,hb,Nat.lt_min] <;> omega
  have down (i : Nat) : min (i-1) h = min i (h+1) - 1 := by omega
  have stay (i : Nat) : min i h = min (min i (h+1)) h := by omega
  have nest (j u v : Nat) (le : v ≤ u) : min j v = min (min j u) v := by
    rw [Nat.min_assoc, Nat.min_eq_right le]
  have same (j u : Nat) : min j (u-1) = min (min j u) (u-1) :=
    nest _ _ _ (Nat.sub_le _ _)
  constructor
  · exact (okAt a b).trans ((show good (min a (h+1)) (min b (min a (h+1))) q = good (min c (h+1)) (min d (min c (h+1))) q by rw [y,x]).trans (okAt c d).symm)
  · constructor
    · intro _
      cases q
      · simp only [key, if_false, Prod.mk.injEq, down]
        exact ⟨x ▸ rfl, (same b _).trans (by rw [y,x,← same])⟩
      · change (min (a-1) h, min (b-1) (min (a-1) h)) = (min (c-1) h, min (d-1) (min (c-1) h))
        simp only [Prod.mk.injEq, down, Nat.sub_min_sub_right]
        exact ⟨congrArg (fun u => u-1) x, congrArg (fun u => u-1) y⟩
    · simp only [key, Prod.mk.injEq]
      constructor
      · rw [stay a, x, ← stay]
      · rw [nest b (min a (h+1)) (min a h) (by omega),
            nest d (min c (h+1)) (min c h) (by omega), y, stay a, x, ← stay]

theorem key_sound (h a b c d : Nat) (e : key h a b = key h c d) : Agree h a b c d := by
  intro qs
  induction qs generalizing h a b c d with
  | nil => simp [trace]
  | cons q qs ih =>
    intro len
    cases h with
    | zero => simp at len
    | succ h =>
      have len' : qs.length ≤ h := by simpa using len
      rcases key_go h a b c d e q with ⟨ok, yes, no⟩
      by_cases p : good a b q = true
      · have pc : good c d q = true := ok ▸ p
        simp [trace,p,pc, ih _ _ _ _ _ (yes p) len']
      · have pc : good c d q ≠ true := ok ▸ p
        simp [trace,p,pc, ih _ _ _ _ _ no len']

private theorem unary (n a b : Nat) : trace a b (List.replicate n false) = List.replicate n true ↔ n ≤ a := by
  induction n generalizing a b with
  | zero => simp [trace,List.replicate]
  | succ n ih =>
    cases a <;> simp [trace,good,List.replicate,ih] <;> omega

private theorem joint (n a b : Nat) : trace a b (List.replicate n true) = List.replicate n true ↔ n ≤ min a b := by
  induction n generalizing a b with
  | zero => simp [trace,List.replicate]
  | succ n ih =>
    cases a <;> cases b <;> simp [trace,good,List.replicate,ih] <;> omega

private theorem lower (h a b c d : Nat) (s : Agree h a b c d) :
    min a h ≤ c ∧ min b (min a h) ≤ min c d := by
  constructor
  · apply (unary _ c d).mp
    rw [← s (List.replicate (min a h) false) (by simp; omega)]
    apply (unary _ _ _).mpr; omega
  · apply (joint _ c d).mp
    rw [← s (List.replicate (min b (min a h)) true) (by simp; omega)]
    apply (joint _ _ _).mpr; omega

theorem exact_key (h a b c d : Nat) : Agree h a b c d ↔ key h a b = key h c d := by
  constructor
  · intro s
    have ⟨l1,l2⟩ := lower h a b c d s
    have ⟨r1,r2⟩ := lower h c d a b (fun qs t => (s qs t).symm)
    simp [key]; omega
  · exact key_sound h a b c d

end Fallback.MixedPorts

#print axioms Fallback.MixedPorts.key_sound
#print axioms Fallback.MixedPorts.exact_key
