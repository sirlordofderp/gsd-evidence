import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Predictive AI-X04. Feature invariance is a mathematical identification
obstruction on specified matched inputs, not an estimate of benchmark accuracy. -/
namespace GSD43.ReflectionLimits
open scoped BigOperators

variable {X Y O : Type}

theorem equal_features_no_exact_reader (feature : X → Y) (target : X → O)
    (u v : X) (same : feature u = feature v) (different : target u ≠ target v) :
    ¬ ∃ read : Y → O, read (feature u) = target u ∧ read (feature v) = target v := by
  rintro ⟨read,hu,hv⟩
  exact different (hu.symm.trans ((congrArg read same).trans hv))

def correct (guess truth : Bool) : ℚ := if guess = truth then 1 else 0

/-- This is exactly the uniform two-input experiment. It says nothing about
overall accuracy when the two inputs have unequal weights or are uncommon. -/
theorem balanced_pair_accuracy (feature : X → Y) (target : X → Bool) (read : Y → Bool)
    (u v : X) (same : feature u = feature v) (different : target u ≠ target v) :
    (correct (read (feature u)) (target u) + correct (read (feature v)) (target v))/2 = 1/2 := by
  rw [same]
  cases read (feature v) <;> cases hu : target u <;> cases hv : target v <;>
    simp [hu, hv] at different <;> norm_num [correct]

variable {G R : Type} [AddCommGroup G] [Fintype G] [CommRing R]

def reflect (x : G → R) : G → R := fun i => x (-i)
def translate (a : G) (x : G → R) : G → R := fun i => x (i+a)
def lag (x : G → R) (a : G) : R := ∑ i, x i * x (i+a)

/-- The involution i ↦ −i−a interchanges the two factors of each cyclic lag. -/
theorem lag_reflection_invariant (x : G → R) (a : G) :
    lag (reflect x) a = lag x a := by
  let e := (Equiv.neg G).trans (Equiv.addRight (-a))
  have e₁ (i : G) : e i = -(i+a) := by simp [e, neg_add_rev, add_comm]
  have e₂ (i : G) : e i+a = -i := by rw [e₁, neg_add_rev]; abel
  calc
    lag (reflect x) a = ∑ i : G, (fun j : G => x j * x (j+a)) (e i) := by
      unfold lag reflect
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change x (-i) * x (-(i+a)) = x (e i) * x (e i+a)
      rw [e₂, e₁, mul_comm]
    _ = lag x a := Equiv.sum_comp e (fun j => x j*x (j+a))

def coefficient (x w : G → R) : R := ∑ i, x i*w i

private theorem reflection_reindexes (x w : G → R) :
    coefficient (reflect x) w = ∑ i : G, x i*w (-i) := by
  calc
    _ = ∑ i : G, (fun j => x j*w (-j)) ((Equiv.neg G) i) := by
      simp [coefficient, reflect]
    _ = _ := Equiv.sum_comp (Equiv.neg G) (fun j => x j*w (-j))

def power (x c s : G → R) : R := coefficient x c ^ 2 + coefficient x s ^ 2

/-- Real quadratures with the standard cosine/sine parity. Thus taking squared
magnitude discards the orientation sign, not only in the example below. -/
theorem parity_power_invariant (x c s : G → R)
    (hc : ∀ i, c (-i) = c i) (hs : ∀ i, s (-i) = -s i) :
    power (reflect x) c s = power x c s := by
  have ge : coefficient (reflect x) c = coefficient x c := by
    rw [reflection_reindexes]; simp [coefficient, hc]
  have go : coefficient (reflect x) s = -coefficient x s := by
    rw [reflection_reindexes]; simp [coefficient, hs, Finset.sum_neg_distrib]
  rw [power, ge, go, power]
  ring

/-- Summing an arbitrary stated observable over a full cyclic orbit removes
the origin mark; translation just permutes the summands. -/
def orbitPool (f : (G → R) → R) (x : G → R) : R := ∑ a, f (translate a x)

theorem pooled_translation_invariant (f : (G → R) → R) (x : G → R) (k : G) :
    orbitPool f (translate k x) = orbitPool f x := by
  let e := Equiv.addRight k
  calc
    _ = ∑ i : G, (fun j => f (translate j x)) (e i) := by
      unfold orbitPool
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      funext i
      simp [e, translate, add_assoc]
    _ = _ := Equiv.sum_comp e (fun j => f (translate j x))

def specimen (i : ZMod 3) : ℚ := if i = 0 then 0 else if i = 1 then 1 else 2

def orientation (x : ZMod 3 → ℚ) : ℚ := x 1 - x (-1)

private theorem specimen_at (i : ZMod 3) :
    specimen i = 0 ↔ i = 0 := by
  by_cases h : i = 0
  · simp [specimen, h]
  · by_cases k : i = 1 <;> norm_num [specimen, h, k]

/-- A concrete signal and its distinct reflected image are not translates.
They agree on every lag and power with even/odd quadratures, but their
orientation mark takes opposite nonzero values. -/
theorem reflected_witness :
    (∀ a : ZMod 3, lag (reflect specimen) a = lag specimen a) ∧
    (∀ c s : ZMod 3 → ℚ, (∀ i, c (-i) = c i) → (∀ i, s (-i) = -s i) →
      power (reflect specimen) c s = power specimen c s) ∧
    orientation specimen = -1 ∧ orientation (reflect specimen) = 1 ∧
    ¬ ∃ k : ZMod 3, translate k specimen = reflect specimen := by
  have z : (-1 : ZMod 3) ≠ 0 := by decide
  have o : (-1 : ZMod 3) ≠ 1 := by decide
  have vz : specimen 0 = 0 := by simp [specimen]
  have vo : specimen 1 = 1 := by simp [specimen]
  have vn : specimen (-1) = 2 := by simp [specimen, z, o]
  refine ⟨lag_reflection_invariant specimen, parity_power_invariant specimen, ?_, ?_, ?_⟩
  · norm_num [orientation, vo, vn]
  · norm_num [orientation, reflect, vo, vn]
  · rintro ⟨k,h⟩
    have hr := congrFun h 0
    have hk : k = 0 := (specimen_at k).mp (by simpa [translate, reflect,vz] using hr)
    subst k
    have ha := congrFun h 1
    simp [translate, reflect, vo, vn] at ha

/-- Separately, an ordinary nontrivial shift changes a designated origin
reading while every global orbit pool stays fixed. -/
theorem origin_witness :
    (∀ f : (ZMod 3 → ℚ) → ℚ, orbitPool f (translate 1 specimen) = orbitPool f specimen) ∧
      specimen 0 = 0 ∧ translate 1 specimen 0 = 1 := by
  refine ⟨fun f => pooled_translation_invariant f specimen 1, ?_, ?_⟩
  · simp [specimen]
  · simp [translate, specimen]

def bank {Q : Type} (c s : Q → G → R) (x : G → R) : (G → R) × (Q → R) :=
  (lag x,fun q => power x (c q) (s q))

/-- Arbitrarily many such powers together with all lags retain the same
obstruction. This is a pointwise equality, not an empirical tie at one sample. -/
theorem bank_equal_on_reflection {Q : Type} (c s : Q → G → R) (x : G → R)
    (hc : ∀ q i, c q (-i) = c q i) (hs : ∀ q i, s q (-i) = -s q i) :
    bank c s (reflect x) = bank c s x := by
  apply Prod.ext
  · exact funext (lag_reflection_invariant x)
  · exact funext (fun q => parity_power_invariant x (c q) (s q) (hc q) (hs q))

def orientationFlag (x : ZMod 3 → ℚ) : Bool := decide (0 < orientation x)

/-- The explicit matched pair enforces exact half accuracy for every
deterministic classifier of this feature bank, with equal pair weights. -/
theorem matched_pair_bank_accuracy {Q : Type} (c s : Q → ZMod 3 → ℚ)
    (hc : ∀ q i, c q (-i) = c q i) (hs : ∀ q i, s q (-i) = -s q i)
    (read : ((ZMod 3 → ℚ) × (Q → ℚ)) → Bool) :
    (correct (read (bank c s (reflect specimen))) (orientationFlag (reflect specimen)) +
      correct (read (bank c s specimen)) (orientationFlag specimen))/2 = 1/2 := by
  apply balanced_pair_accuracy (bank c s) orientationFlag read
  · exact bank_equal_on_reflection c s specimen hc hs
  · unfold orientationFlag
    rw [reflected_witness.2.2.1, reflected_witness.2.2.2.1]
    norm_num

end GSD43.ReflectionLimits
