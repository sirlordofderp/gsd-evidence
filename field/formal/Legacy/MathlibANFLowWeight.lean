import MathlibANFReverse

namespace UCFH.ANFLowWeight

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFReverse

def below : (n : Nat) → Cube n → Cube n → Prop
  | 0, _, _ => True
  | n + 1, (b, x), (c, m) => (b = true → c = true) ∧ below n x m

theorem below_weight (n : Nat) (x m : Cube n) (h : below n x m) :
    weight n x ≤ weight n m := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rcases x with ⟨b, x⟩
    rcases m with ⟨c, m⟩
    change (b = true → c = true) ∧ below n x m at h
    have ht := ih x m h.2
    cases b <;> cases c
    · exact ht
    · change weight n x ≤ weight n m + 1
      omega
    · cases h.1 rfl
    · change weight n x + 1 ≤ weight n m + 1
      omega

theorem extract_local (n : Nat) (m : Cube n) (f g : Cube n → ZMod 2)
    (h : ∀ x, below n x m → f x = g x) :
    extract n m f = extract n m g := by
  induction n with
  | zero => exact h () True.intro
  | succ n ih =>
    rcases m with ⟨b, m⟩
    cases b with
    | false =>
      change extract n m (fun x => f (false, x)) = extract n m (fun x => g (false, x))
      apply ih
      intro x hx
      exact h (false, x) ⟨fun hb => hb, hx⟩
    | true =>
      change extract n m (fun x => f (true, x) - f (false, x)) =
        extract n m (fun x => g (true, x) - g (false, x))
      apply ih
      intro x hx
      rw [h (true, x) ⟨fun _ => rfl, hx⟩, h (false, x) ⟨fun _ => rfl, hx⟩]

theorem coefficients_ext (n : Nat) (a b : Coeffs n)
    (h : ∀ m, coefficient n a m = coefficient n b m) : a = b := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rcases a with ⟨a₀, a₁⟩
    rcases b with ⟨b₀, b₁⟩
    have h₀ : a₀ = b₀ := ih _ _ (fun m => h (false, m))
    have h₁ : a₁ = b₁ := ih _ _ (fun m => h (true, m))
    exact Prod.ext h₀ h₁

theorem low_weight_identifies (n d : Nat) (f g : Cube n → ZMod 2)
    (hf : DegreeBound n d (compile n f)) (hg : DegreeBound n d (compile n g))
    (h : ∀ x, weight n x ≤ d → f x = g x) : f = g := by
  have hc : compile n f = compile n g := by
    apply coefficients_ext n
    intro m
    by_cases hm : weight n m ≤ d
    · rw [← extract_eq_coefficient, ← extract_eq_coefficient]
      apply extract_local
      intro x hx
      exact h x ((below_weight n x m hx).trans hm)
    · have hd : d < weight n m := Nat.lt_of_not_ge hm
      rw [hf m hd, hg m hd]
  calc
    f = eval n (compile n f) := (funext (eval_compile n f)).symm
    _ = eval n (compile n g) := congrArg (eval n) hc
    _ = g := funext (eval_compile n g)

#print axioms below_weight
#print axioms extract_local
#print axioms coefficients_ext
#print axioms low_weight_identifies

end UCFH.ANFLowWeight
