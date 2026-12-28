import MathlibANFQueryOptimal
import MathlibSphereVolume
import Mathlib.Algebra.BigOperators.Fin

namespace UCFH.ANFQueryCount

open UCFH.BooleanANF UCFH.ANFDegree UCFH.ANFQueryOptimal
open BigOperators

def bits : (n : Nat) → Cube n → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, (b,x) => Fin.cases b (bits n x)

def ofBits : (n : Nat) → (Fin n → Bool) → Cube n
  | 0, _ => ()
  | n + 1, b => (b 0, ofBits n (fun i => b i.succ))

theorem ofBits_bits (n : Nat) (x : Cube n) : ofBits n (bits n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩
    have ht : (fun i => bits (n+1) (b,x) i.succ) = bits n x := by
      funext i
      simp [bits]
    have hh : bits (n+1) (b,x) 0 = b := by simp [bits]
    rw [ofBits, hh, ht, ih]

theorem bits_ofBits (n : Nat) (b : Fin n → Bool) : bits n (ofBits n b) = b := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [bits, ofBits]
    · simpa [bits, ofBits] using congrFun (ih (fun j => b j.succ)) j

def support (n : Nat) (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bits n x i = true)

theorem weight_eq_sum (n : Nat) (x : Cube n) :
    weight n x = ∑ i : Fin n, (if bits n x i = true then (1 : Nat) else 0) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rcases x with ⟨b,x⟩
    rw [Fin.sum_univ_succ]
    cases b <;> simp [weight, bits, ← ih x, Nat.add_comm]

theorem support_card (n : Nat) (x : Cube n) : (support n x).card = weight n x := by
  calc
    (support n x).card = ∑ _i in support n x, (1 : Nat) := by simp
    _ = ∑ i : Fin n, (if bits n x i = true then (1 : Nat) else 0) := by
      rw [support, Finset.sum_filter]
    _ = weight n x := (weight_eq_sum n x).symm

def maskOfSupport (n : Nat) (s : Finset (Fin n)) : Cube n :=
  ofBits n (fun i => decide (i ∈ s))

theorem support_roundtrip (n : Nat) (s : Finset (Fin n)) :
    support n (maskOfSupport n s) = s := by
  ext i
  simp [support, maskOfSupport, bits_ofBits]

theorem cube_roundtrip (n : Nat) (x : Cube n) :
    maskOfSupport n (support n x) = x := by
  have he : (fun i => decide (i ∈ support n x)) = bits n x := by
    funext i
    cases h : bits n x i <;> simp [support, h]
  rw [maskOfSupport, he, ofBits_bits]

def maskEquiv (n d : Nat) : MaskLE n d ≃ UCFH.SpherePacking.Mask n d where
  toFun x := ⟨support n x.val, by rw [support_card]; exact x.property⟩
  invFun s := ⟨maskOfSupport n s.val, by
    rw [← support_card, support_roundtrip]
    exact s.property⟩
  left_inv x := Subtype.ext (cube_roundtrip n x.val)
  right_inv s := Subtype.ext (support_roundtrip n s.val)

noncomputable def maskFintype (n d : Nat) : Fintype (MaskLE n d) :=
  Fintype.ofEquiv _ (maskEquiv n d).symm

theorem exact_query_count (n d : Nat) [Fintype (MaskLE n d)] :
    Fintype.card (MaskLE n d) = UCFH.RobustCounting.binomialTail n (d+1) :=
  (Fintype.card_congr (maskEquiv n d)).trans (UCFH.SpherePacking.mask_volume n d)

theorem binomial_answer_lower (n d b : Nat)
    (answers : Promised n d → (Fin b → ZMod 2))
    (recover : (Fin b → ZMod 2) → Promised n d)
    (h : ∀ f, recover (answers f) = f) :
    UCFH.RobustCounting.binomialTail n (d+1) ≤ b := by
  letI := maskFintype n d
  rw [← exact_query_count n d]
  exact fixed_answer_lower n d b answers recover h

#print axioms support_card
#print axioms maskEquiv
#print axioms exact_query_count
#print axioms binomial_answer_lower

end UCFH.ANFQueryCount
