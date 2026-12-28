import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

/-! BRG-047: exact reciprocal optimization for fixed finite good sets,
using single-draw priors and nonnegative real-valued fractional weights.
The optimization here is over mathematical weights, not device work. -/
namespace GSD34.FractionalReliability

open scoped BigOperators
open Set Finset

variable {L Q : Type*} [Fintype L]

noncomputable def mass (S : Finset L) (v : L → ℝ) : ℝ :=
  ∑ l ∈ S, v l

noncomputable def total (v : L → ℝ) : ℝ := mass univ v

def PMass (p : L → ℝ) : Prop := (∀ l, 0 ≤ p l) ∧ total p = 1

def Covers (G : Q → Finset L) (w : L → ℝ) : Prop :=
  (∀ l, 0 ≤ w l) ∧ ∀ q, 1 ≤ mass (G q) w

theorem mass_div (S : Finset L) (v : L → ℝ) (c : ℝ) :
    mass S (fun l => v l / c) = mass S v / c := by
  exact (Finset.sum_div _ _ _).symm

theorem mass_le_total (S : Finset L) (v : L → ℝ) (hv : ∀ l, 0 ≤ v l) :
    mass S v ≤ total v := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hv l)

/-- Normalize a fractional cover to a single prior on all labels. -/
theorem cover_to_prior [Nonempty Q] (G : Q → Finset L) {w : L → ℝ} (h : Covers G w) :
    1 ≤ total w ∧
    PMass (fun l => w l / total w) ∧
    ∀ q, 1 / total w ≤ mass (G q) (fun l => w l / total w) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have onele : 1 ≤ total w := (h.2 q).trans (mass_le_total (G q) w h.1)
  have pos : 0 < total w := zero_lt_one.trans_le onele
  refine ⟨onele, ⟨fun l => div_nonneg (h.1 l) pos.le, ?_⟩, ?_⟩
  · rw [total, mass_div, ← total, div_self pos.ne']
  · intro q
    rw [mass_div]
    exact div_le_div_of_nonneg_right (h.2 q) pos.le

/-- Any strictly positive simultaneous guarantee yields a cover of reciprocal cost. -/
theorem prior_to_cover (G : Q → Finset L) {p : L → ℝ} {m : ℝ}
    (hm : 0 < m) (hp : PMass p) (floors : ∀ q, m ≤ mass (G q) p) :
    Covers G (fun l => p l / m) ∧ total (fun l => p l / m) = 1 / m := by
  refine ⟨⟨fun l => div_nonneg (hp.1 l) hm.le, ?_⟩, ?_⟩
  · intro q
    rw [mass_div, le_div_iff hm, one_mul]
    exact floors q
  · rw [total, mass_div, ← total, hp.2]

variable [Fintype Q] [Nonempty Q]

noncomputable def reliability (G : Q → Finset L) (p : L → ℝ) : ℝ :=
  (Finset.univ : Finset Q).inf' Finset.univ_nonempty (fun q => mass (G q) p)

theorem le_reliability_iff (G : Q → Finset L) (p : L → ℝ) (m : ℝ) :
    m ≤ reliability G p ↔ ∀ q, m ≤ mass (G q) p := by
  simp [reliability, Finset.le_inf'_iff]

private theorem continuous_mass (S : Finset L) : Continuous (mass S) := by
  exact continuous_finset_sum S (fun l _ => continuous_apply l)

private theorem simplex_compact : IsCompact {p : L → ℝ | PMass p} := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : L => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have closed : IsClosed {p : L → ℝ | PMass p} := by
    have hnon : IsClosed (Set.pi Set.univ (fun _ : L => Set.Ici (0:ℝ))) :=
      isClosed_set_pi (fun _ _ => isClosed_Ici)
    have heq : IsClosed ((total : (L → ℝ) → ℝ) ⁻¹' ({1} : Set ℝ)) :=
      isClosed_singleton.preimage (continuous_mass _)
    convert hnon.inter heq using 1
    ext p
    simp [PMass, Pi.le_def]
  apply hbox.of_isClosed_subset closed
  intro p hp
  change PMass p at hp
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro l
  refine ⟨hp.1 l, ?_⟩
  simpa [mass, hp.2] using mass_le_total ({l} : Finset L) p hp.1

/-- With nonempty good sets the attained max-min guarantee is positive,
and normalization of that optimizer gives an attained minimum cover. -/
theorem attained_reciprocals (G : Q → Finset L) (nonempty : ∀ q, (G q).Nonempty) :
    ∃ p w, PMass p ∧ Covers G w ∧ 0 < reliability G p ∧
      (∀ p', PMass p' → reliability G p' ≤ reliability G p) ∧
      (∀ w', Covers G w' → total w ≤ total w') ∧
      total w = 1 / reliability G p ∧ reliability G p = 1 / total w := by
  have hunit : Covers G (fun _ => (1 : ℝ)) := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    intro q
    obtain ⟨l, hl⟩ := nonempty q
    unfold mass
    exact Finset.single_le_sum (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) hl
  obtain ⟨hcost, hprior, hbound⟩ := cover_to_prior G hunit
  have hnon : ({p : L → ℝ | PMass p} : Set (L → ℝ)).Nonempty := ⟨_, hprior⟩
  have hc : Continuous (reliability G) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty (fun q _ => continuous_mass (G q))
  obtain ⟨p, hp, maxp⟩ := simplex_compact.exists_isMaxOn hnon hc.continuousOn
  have positive : 0 < reliability G p := by
    have hh := (le_reliability_iff G _ _).mpr hbound
    exact (div_pos zero_lt_one (zero_lt_one.trans_le hcost)).trans_le
      (hh.trans (maxp hprior))
  obtain ⟨hw, hvalue⟩ := prior_to_cover G positive hp
    ((le_reliability_iff G p _).mp le_rfl)
  refine ⟨p, (fun l => p l / reliability G p), hp, hw, positive,
    fun p' hp' => maxp hp', ?_, hvalue, ?_⟩
  · intro w' hw'
    obtain ⟨hwpos, hprob, hmin⟩ := cover_to_prior G hw'
    have hm := ((le_reliability_iff G _ _).mpr hmin).trans (maxp hprob)
    have pos' : 0 < total w' := zero_lt_one.trans_le hwpos
    rw [hvalue]
    apply (div_le_iff positive).mpr
    have h := (div_le_iff pos').mp hm
    simpa [mul_comm] using h
  · rw [hvalue, one_div, one_div, inv_inv]

section FixedEvent

variable [DecidableEq L]

noncomputable def tilted (S : Finset L) (p : L → ℝ) (s : ℝ) (l : L) : ℝ :=
  if l ∈ S then p l * (s / mass S p)
  else p l * ((1-s) / (1 - mass S p))

private theorem mass_compl (S : Finset L) (p : L → ℝ) :
    mass (univ \ S) p = total p - mass S p := by
  exact Finset.sum_sdiff_eq_sub (Finset.subset_univ _)

/-- For a single fixed event of baseline mass strictly between zero and
one, reweight its two cells proportionally to attain any target mass
in [0,1]. This is a feasible distribution, not a divergence bound. -/
theorem fixed_event_tilt (S : Finset L) (p : L → ℝ) (s : ℝ)
    (hp : PMass p) (hm0 : 0 < mass S p) (hm1 : mass S p < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    PMass (tilted S p s) ∧ mass S (tilted S p s) = s ∧
    (∀ l ∈ S, tilted S p s l = p l * (s / mass S p)) ∧
    (∀ l ∉ S, tilted S p s l = p l * ((1-s) / (1 - mass S p))) := by
  have hc : 0 < 1 - mass S p := sub_pos.mpr hm1
  have hs : mass S (tilted S p s) = s := by
    unfold mass
    calc
      (∑ l ∈ S, tilted S p s l) =
          ∑ l ∈ S, p l * (s / mass S p) :=
        Finset.sum_congr rfl (fun l hl => if_pos hl)
      _ = s := by
        rw [← Finset.sum_mul]
        change mass S p * (s / mass S p) = s
        field_simp [hm0.ne']
  have hout : mass (univ \ S) (tilted S p s) = 1 - s := by
    calc
      mass (univ \ S) (tilted S p s) =
          ∑ l ∈ (univ \ S), p l * ((1 - s) / (1 - mass S p)) :=
        Finset.sum_congr rfl (fun l hl => if_neg (Finset.mem_sdiff.mp hl).2)
      _ = 1 - s := by
        rw [← Finset.sum_mul]
        change mass (univ \ S) p * ((1 - s) / (1 - mass S p)) = 1 - s
        rw [mass_compl, hp.2]
        field_simp [hc.ne']
  refine ⟨⟨?_, ?_⟩, hs, fun l hl => if_pos hl, fun l hl => if_neg hl⟩
  · intro l
    unfold tilted
    split
    · exact mul_nonneg (hp.1 l) (div_nonneg hs0 hm0.le)
    · exact mul_nonneg (hp.1 l) (div_nonneg (sub_nonneg.mpr hs1) hc.le)
  · rw [mass_compl, hs] at hout
    linarith

end FixedEvent

end GSD34.FractionalReliability
