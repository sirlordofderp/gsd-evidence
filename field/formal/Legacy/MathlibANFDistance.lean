import MathlibANFDegree
import MathlibReedMuller

namespace UCFH.ANFDistance

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ReedMuller

def chart : (n : ℕ) → (Cube n → ZMod 2) → Table n
  | 0, f => decide (f () = 1)
  | n+1, f => (chart n (fun x => f (false,x)), chart n (fun x => f (true,x)))

theorem chart_diff (n : ℕ) (f g : Cube n → ZMod 2) :
    chart n (fun x => f x - g x) = diff n (chart n g) (chart n f) := by
  induction n with
  | zero =>
    have h : ∀ a b : ZMod 2, decide (a-b=1) = xor (decide (b=1)) (decide (a=1)) := by decide
    exact h (f ()) (g ())
  | succ n ih =>
    simp only [chart, diff, ih]

theorem positive_iff (n : ℕ) (f : Cube n → ZMod 2) :
    0 < ReedMuller.weight n (chart n f) ↔ ∃ x, f x ≠ 0 := by
  induction n with
  | zero =>
    have hb : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
    constructor
    · intro h
      refine ⟨(), (hb _).mpr ?_⟩
      by_contra hbad
      simp [chart, ReedMuller.weight, hbad] at h
    · rintro ⟨⟨⟩,h⟩
      simp [chart, ReedMuller.weight, (hb _).mp h]
  | succ n ih =>
    change 0 < ReedMuller.weight n (chart n (fun x => f (false,x))) +
      ReedMuller.weight n (chart n (fun x => f (true,x))) ↔ ∃ x, f x ≠ 0
    constructor
    · intro h
      by_cases h₀ : 0 < ReedMuller.weight n (chart n (fun x => f (false,x)))
      · obtain ⟨x,hx⟩ := (ih _).mp h₀
        exact ⟨(false,x),hx⟩
      · have h₁ : 0 < ReedMuller.weight n (chart n (fun x => f (true,x))) := by omega
        obtain ⟨x,hx⟩ := (ih _).mp h₁
        exact ⟨(true,x),hx⟩
    · rintro ⟨⟨bit,x⟩,hx⟩
      cases bit with
      | false =>
        have h := (ih (fun y => f (false,y))).mpr ⟨x,hx⟩
        omega
      | true =>
        have h := (ih (fun y => f (true,y))).mpr ⟨x,hx⟩
        omega

theorem eval_zero_coeffs (n : ℕ) (c : Coeffs n)
    (hc : ∀ m, coefficient n c m = 0) (x : Cube n) : eval n c x = 0 := by
  induction n with
  | zero => exact hc ()
  | succ n ih =>
    rcases c with ⟨a,b⟩
    rcases x with ⟨bit,x⟩
    have ha := ih a (fun m => hc (false,m)) x
    have hb := ih b (fun m => hc (true,m)) x
    cases bit <;> simp [eval, ha, hb]

theorem ANF_to_bounded (n d : ℕ) (f : Cube n → ZMod 2)
    (h : DegreeBound n d (compile n f)) : Bounded n d (chart n f) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    let f₀ : Cube n → ZMod 2 := fun x => f (false,x)
    let f₁ : Cube n → ZMod 2 := fun x => f (true,x)
    let delta : Cube n → ZMod 2 := fun x => f₁ x - f₀ x
    change DegreeBound (n+1) d (compile n f₀, compile n delta) at h
    change Bounded (n+1) d (chart n f₀, chart n f₁)
    cases d with
    | zero =>
      change Bounded n 0 (chart n f₀) ∧ chart n f₀ = chart n f₁
      refine ⟨ih 0 f₀ (fun m hm => h (false,m) hm), ?_⟩
      have hone : ∀ m : Cube n, coefficient n (compile n delta) m = 0 := by
        intro m
        exact h (true,m) (Nat.zero_lt_succ _)
      have he : f₀ = f₁ := by
        funext x
        have hz := eval_zero_coeffs n (compile n delta) hone x
        rw [eval_compile] at hz
        exact (sub_eq_zero.mp hz).symm
      rw [he]
    | succ d =>
      change Bounded n (d+1) (chart n f₀) ∧
        Bounded n d (diff n (chart n f₀) (chart n f₁))
      obtain ⟨h₀,hdelta⟩ := (degree_successor_iff n d _ _).mp h
      exact ⟨ih (d+1) f₀ h₀, chart_diff n f₁ f₀ ▸ ih d delta hdelta⟩

theorem actual_membership_distance (n d : ℕ) (f : Cube n → ZMod 2)
    (h : DegreeBound n d (compile n f)) (hne : ∃ x, f x ≠ 0) :
    2^n ≤ 2^d * ReedMuller.weight n (chart n f) :=
  relative_distance n d (chart n f) (ANF_to_bounded n d f h) ((positive_iff n f).mpr hne)

#print axioms chart_diff
#print axioms positive_iff
#print axioms ANF_to_bounded
#print axioms actual_membership_distance

end UCFH.ANFDistance
