import Mathlib.Tactic
import PosteriorClass

/-! Atlas BRG-048, classical positive output support.  The statistical equality
conditions are supplied as two joint-table factorizations; no KL claim is made. -/
namespace GSD35.ClassAllocation
open scoped BigOperators
noncomputable section
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

def classes [Fintype Y] (post : Y → X → ℝ) : Finset (X → ℝ) := by
  classical exact Finset.univ.image post

def label [Fintype Y] (post : Y → X → ℝ) (y : Y) : ↥(classes post) := by
  classical exact ⟨post y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩

def used [Fintype Z] (mass : Z → Y → ℝ) : Finset Z := by
  classical exact Finset.univ.filter (fun z => ∃ y, 0 < mass z y)

/-- At any positive edge two factorizations of the same joint table
give equality of the full posterior vectors, coordinate by coordinate. -/
theorem positive_edge {joint : X → Z → Y → ℝ} {mass : Z → Y → ℝ}
    {mid : Z → X → ℝ} {post : Y → X → ℝ}
    (forward : ∀ x z y, joint x z y = mass z y * mid z x)
    (reverse : ∀ x z y, joint x z y = mass z y * post y x)
    {z : Z} {y : Y} (h : 0 < mass z y) : mid z = post y := by
  funext x
  exact mul_left_cancel₀ (ne_of_gt h) ((forward x z y).symm.trans (reverse x z y))

/-- Only active class labels are counted. Y denotes the positive-marginal
output support; there is no assumption that every Z label is used. -/
theorem active_label_lower [Fintype Y] [Fintype Z]
    {joint : X → Z → Y → ℝ} {mass : Z → Y → ℝ}
    {mid : Z → X → ℝ} {post : Y → X → ℝ}
    (forward : ∀ x z y, joint x z y = mass z y * mid z x)
    (reverse : ∀ x z y, joint x z y = mass z y * post y x)
    (positive_output : ∀ y, 0 < ∑ z, mass z y) :
    (classes post).card ≤ (used mass).card := by
  classical
  have hsub : classes post ⊆ (used mass).image mid := by
    intro q hq
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    have hex : ∃ z, 0 < mass z y := by
      by_contra! h
      exact not_lt_of_ge (Finset.sum_nonpos (fun z _ => h z)) (positive_output y)
    obtain ⟨z, hz⟩ := hex
    have hu : z ∈ used mass := by
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, hz⟩
    exact Finset.mem_image.mpr ⟨z, hu, positive_edge forward reverse hz⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

variable [Fintype Y] (post : Y → X → ℝ)
def fiber (c : ↥(classes post)) : Finset Y := by
  classical exact Finset.univ.filter (fun y => label post y = c)

def encode (W : X → Y → ℝ) (x : X) (c : ↥(classes post)) : ℝ :=
  ∑ y ∈ fiber post c, W x y

def decode (p : Y → ℝ) (c : ↥(classes post)) (y : Y) : ℝ := by
  classical exact if label post y = c then p y / (∑ j ∈ fiber post c, p j) else 0

private theorem label_mem (y : Y) : y ∈ fiber post (label post y) := by
  classical simp [fiber]

private theorem mass_pos (p : Y → ℝ) (hp : ∀ y, 0 < p y) (c : ↥(classes post)) :
    0 < ∑ y ∈ fiber post c, p y := by
  classical
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp c.property
  have hy' : label post y = c := Subtype.ext hy
  apply Finset.sum_pos (fun j _ => hp j)
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩⟩

/-- Both stages are nonnegative normalized channels. No spare labels and no
zero-mass output coordinates are needed by this construction. -/
theorem stochastic_stages (W : X → Y → ℝ) (p : Y → ℝ)
    (hn : ∀ x y, 0 ≤ W x y) (hW : ∀ x, ∑ y, W x y = 1) (hp : ∀ y, 0 < p y) :
    (∀ x c, 0 ≤ encode post W x c) ∧ (∀ x, ∑ c, encode post W x c = 1) ∧
    (∀ c y, 0 ≤ decode post p c y) ∧ (∀ c, ∑ y, decode post p c y = 1) := by
  classical
  refine ⟨fun x c => Finset.sum_nonneg (fun j _ => hn x j), ?_, ?_, ?_⟩
  · intro x
    exact (Finset.sum_fiberwise Finset.univ (label post) (W x)).trans (hW x)
  · intro c y
    unfold decode
    split
    · exact div_nonneg (hp y).le (mass_pos post p hp c).le
    · rfl
  · intro c
    simpa [decode, fiber, Finset.sum_filter] using
      GSD9.PosteriorClass.within_class_total (fiber post c) p (mass_pos post p hp c)

/-- The class-based sampler reproduces the given channel row at each output.
Bayes' equations and full positivity on the chosen supports are explicit. -/
theorem class_sampler_exact (W : X → Y → ℝ) (p : Y → ℝ) (mu : X → ℝ)
    (hp : ∀ y, 0 < p y) (hm : ∀ x, 0 < mu x)
    (bayes : ∀ x y, mu x * W x y = post y x * p y) (x : X) (y : Y) :
    (∑ c, encode post W x c * decode post p c y) = W x y := by
  classical
  have h := GSD9.PosteriorClass.resampling (fiber post (label post y)) (W x) p
    (mu x) (post y x) (hm x) (mass_pos post p hp _) (by
      intro j hj
      have eq : label post j = label post y := (Finset.mem_filter.mp hj).2
      have pv : post j = post y := congrArg Subtype.val eq
      rw [← pv, bayes]) y (label_mem post y)
  calc
    _ = encode post W x (label post y) * decode post p (label post y) y := by
      apply Finset.sum_eq_single_of_mem (label post y) (Finset.mem_univ _)
      intro c _ hc
      simp [decode, Ne.symm hc]
    _ = W x y := by simpa [decode, encode] using h.symm

/-- The actual positive pair mass when the intermediate label is the
posterior class of the output. -/
def edge (p : Y → ℝ) (c : ↥(classes post)) (y : Y) : ℝ := by
  classical exact if label post y = c then p y else 0

/-- The sampler realizes both factorizations used by the lower bound, with
midpoint posterior equal to the class vector itself. -/
theorem sampler_joint (W : X → Y → ℝ) (p : Y → ℝ) (mu : X → ℝ)
    (hp : ∀ y, 0 < p y) (hm : ∀ x, 0 < mu x)
    (bayes : ∀ x y, mu x * W x y = post y x * p y)
    (x : X) (c : ↥(classes post)) (y : Y) :
    mu x * (encode post W x c * decode post p c y) = edge post p c y * c.val x ∧
    mu x * (encode post W x c * decode post p c y) = edge post p c y * post y x := by
  classical
  by_cases eq : label post y = c
  · subst c
    have exactcell := class_sampler_exact post W p mu hp hm bayes x y
    have sole : (∑ c, encode post W x c * decode post p c y) =
        encode post W x (label post y) * decode post p (label post y) y := by
      apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
      intro c _ hc
      simp [decode, Ne.symm hc]
    rw [← sole, exactcell, bayes]
    simp [edge, label, mul_comm]
  · simp [decode, edge, eq]

/-- If p is the actual output marginal of the supplied channel, edge is the
actual class/output marginal of the constructed three-variable joint table. -/
theorem edge_is_marginal [Fintype X] (W : X → Y → ℝ) (p : Y → ℝ) (mu : X → ℝ)
    (hp : ∀ y, 0 < p y) (hm : ∀ x, 0 < mu x)
    (bayes : ∀ x y, mu x * W x y = post y x * p y)
    (marginal : ∀ y, ∑ x, mu x * W x y = p y)
    (c : ↥(classes post)) (y : Y) :
    (∑ x, mu x * (encode post W x c * decode post p c y)) = edge post p c y := by
  classical
  by_cases eq : label post y = c
  · have h : ∀ x, mu x * (encode post W x c * decode post p c y) = mu x * W x y := by
      intro x
      rw [(sampler_joint post W p mu hp hm bayes x c y).2, bayes]
      simp [edge, eq, mul_comm]
    simp only [h, marginal]
    simp [edge, eq]
  · simp [decode, edge, eq]

/-- Every output has its specified marginal and every class slot is used,
including when several differently named outputs share that slot. -/
theorem class_slots_used (p : Y → ℝ) (hp : ∀ y, 0 < p y) :
    (∀ y, ∑ c, edge post p c y = p y) ∧
    (used (edge post p)).card = (classes post).card := by
  classical
  refine ⟨?_, ?_⟩
  · intro y
    simp [edge]
  · have h : used (edge post p) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro c
      obtain ⟨y, _, hv⟩ := Finset.mem_image.mp c.property
      have eq : label post y = c := Subtype.ext hv
      simp only [used, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨y, by simpa [edge, eq] using hp y⟩
    rw [h, Finset.card_univ, Fintype.card_coe]

end
end GSD35.ClassAllocation
