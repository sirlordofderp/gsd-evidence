import MathlibMembershipRobust
import MathlibRobustDecoder

namespace UCFH.MembershipRobust
open UCFH.BooleanANF UCFH.ANFDegree UCFH.BiasedRobust UCFH.RobustLinear

variable {I T : Type*}

theorem membership_unique (tests : Finset T) (n d k e : ℕ) (hd : d ≤ n)
    (forms : T → Cube n → ZMod 2) (hyp : I → Cube n → ZMod 2)
    (degree : ∀ t ∈ tests, DegreeBound n d (compile n (forms t)))
    (nonzero : ∀ t ∈ tests, ∃ x, forms t x ≠ 0)
    (cover : ∀ i j, i ≠ j → ∃ t ∈ tests, ∀ x, forms t x = hyp i x - hyp j x)
    (budget : tests.card * bad (2^n) (2^(n-d)) k (2*e+1) < (2^n)^k) :
    ∃ p : List (Cube n), p.length = k ∧
      ∀ received : List (ZMod 2), received.length = k → ∀ i j : I,
      dist (p.map (hyp i)) received ≤ e →
      dist (p.map (hyp j)) received ≤ e → i = j := by
  obtain ⟨p,hp,hs⟩ := membership_pair_distance tests n d k e hd forms hyp degree nonzero cover budget
  have sep : ∀ i j, i ≠ j → 2*e+1 ≤ dist (p.map (hyp i)) (p.map (hyp j)) := by
    intro i j hij
    rw [dist_map]
    exact hs i j hij
  refine ⟨p,hp,?_⟩
  intro received hr i j hi hj
  exact unique_within_radius (fun a => p.map (hyp a)) e sep received i j
    (by simp [hp, hr]) (by simp [hp, hr]) hi hj

#print axioms membership_unique

end UCFH.MembershipRobust
