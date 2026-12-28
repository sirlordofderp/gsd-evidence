import Mathlib.Tactic
namespace GSD18.ReplacementPosterior
variable {W : Type} [DecidableEq W]
def short (a b : ℚ) (u v : W) := (if u = v then a else 0) + b
def long (a b c : ℚ) (shift : W → W → Bool) (u v : W) :=
  (if shift u v then a*c else 0) + b
def post (a b c : ℚ) (shift : W → W → Bool) (u v : W) :=
  short a b u v / (short a b u v + long a b c shift u v)
theorem diagonal_gt (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hc' : c < 1) (s : W → W → Bool) (u : W) : 1/2 < post a b c s u u := by
  cases h : s u u <;> simp [post, short, long, h] <;>
    apply (lt_div_iff (by positivity)).mpr <;> norm_num1 <;> nlinarith [mul_pos ha (sub_pos.mpr hc')]
theorem offdiag_le (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (s : W → W → Bool) {u v : W} (hne : u ≠ v) : post a b c s u v ≤ 1/2 := by
  cases h : s u v <;> simp [post, short, long, h, hne] <;>
    apply (div_le_iff (by positivity)).mpr <;> norm_num1 <;> nlinarith [mul_nonneg ha.le hc]
theorem exact_cache_injective {L : Type} (a b c : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : c < 1) (s : W → W → Bool) (enc : W → L)
    (dec : L → W → ℚ) (valid : ∀ u v, dec (enc u) v = post a b c s u v) :
    Function.Injective enc := by
  intro u v eq
  by_contra h
  have h₁ := diagonal_gt a b c ha hb hc hc' s u
  have h₂ := offdiag_le a b c ha hb hc s (Ne.symm h)
  rw [← valid, eq, valid] at h₁
  exact (not_lt_of_ge h₂) h₁
end GSD18.ReplacementPosterior
