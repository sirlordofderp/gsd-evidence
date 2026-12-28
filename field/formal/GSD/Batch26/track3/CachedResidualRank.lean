import Mathlib.LinearAlgebra.Dual
import Mathlib.Data.ZMod.Basic

/-! Named, same-source Boolean evaluations: the rank deficit measures the exact
number of additional rows needed on an all-zero transcript. Source: Ω50 C46/G5 L2.
Here a row is a linear functional on a promised residual space and the full family
is assumed to separate residuals, as point evaluation does on a space of functions. -/
namespace GSD.B26.CachedResidualRank

open FiniteDimensional
abbrev Bit := ZMod 2

universe v
variable {X : Type*}

private theorem select_rows (d : ℕ) :
    ∀ (U : Type v) [AddCommGroup U] [Module Bit U] [FiniteDimensional Bit U]
      (row : X → U →ₗ[Bit] Bit), finrank Bit U = d →
      (∀ u, (∀ x, row x u = 0) → u = 0) →
      ∃ qs : List X, qs.length = d ∧ ∀ u, (∀ x ∈ qs, row x u = 0) → u = 0 := by
  induction d with
  | zero =>
    intro U _ _ _ row hd _
    haveI : Subsingleton U := finrank_zero_iff.mp hd
    exact ⟨[],rfl,fun u _ => Subsingleton.elim u 0⟩
  | succ d ih =>
    intro U _ _ _ row hd sep
    obtain ⟨u, hu⟩ : ∃ u : U, u ≠ 0 :=
      (finrank_pos_iff_exists_ne_zero (R := Bit)).mp (hd.symm ▸ Nat.zero_lt_succ d)
    have hx : ∃ x, row x u ≠ 0 := by
      by_contra! hn
      exact hu (sep u hn)
    obtain ⟨a, ha⟩ := hx
    have hn : row a ≠ 0 := by
      intro hz
      simp [hz] at ha
    let K := LinearMap.ker (row a)
    let rest : X → K →ₗ[Bit] Bit := fun x => (row x).comp K.subtype
    have hk : finrank Bit K = d := by
      have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hn
      exact Nat.succ.inj (hh.trans hd)
    have hs : ∀ w : K, (∀ x, rest x w = 0) → w = 0 := by
      intro w hw
      exact Subtype.ext (sep (w : U) hw)
    obtain ⟨qs, hc, hit⟩ := ih K rest hk hs
    refine ⟨a :: qs, by simp [hc], ?_⟩
    intro w hw
    have wK : w ∈ K := hw a (List.mem_cons_self _ _)
    exact congrArg Subtype.val (hit ⟨w,wK⟩ (fun x hx => hw x (List.mem_cons_of_mem _ hx)))

variable {W : Type v} [AddCommGroup W] [Module Bit W] [FiniteDimensional Bit W]
variable {V : Type*} [AddCommGroup V] [Module Bit V]

/-- The untested residual space on a zero cache has the rank deficit dimension. -/
theorem cache_deficit (cache : W →ₗ[Bit] V) :
    finrank Bit (LinearMap.ker cache) = finrank Bit W - finrank Bit (LinearMap.range cache) := by
  have hr := cache.finrank_range_add_finrank_ker
  omega

/-- Restrict the separating point-readout family to the kernel of the cache.
The chosen rows are actual members of that family, not arbitrary new linear queries. -/
theorem enough_named_rows (cache : W →ₗ[Bit] V) (row : X → W →ₗ[Bit] Bit)
    (sep : ∀ w, (∀ x, row x w = 0) → w = 0) :
    ∃ qs : List X, qs.length = finrank Bit W - finrank Bit (LinearMap.range cache) ∧
      ∀ w, cache w = 0 → (∀ x ∈ qs, row x w = 0) → w = 0 := by
  let K := LinearMap.ker cache
  let rest : X → K →ₗ[Bit] Bit := fun x => (row x).comp K.subtype
  have hsep : ∀ w : K, (∀ x, rest x w = 0) → w = 0 := by
    intro w hw
    exact Subtype.ext (sep (w : W) hw)
  obtain ⟨qs,hc,hit⟩ := select_rows _ K rest rfl hsep
  exact ⟨qs,hc.trans (cache_deficit cache),fun w hw h =>
    congrArg Subtype.val (hit ⟨w,hw⟩ h)⟩

/-- Even arbitrary scalar linear readouts, if too few, cannot separate zero from
a nonzero residual consistent with the same cache on the all-zero transcript. -/
theorem short_transcript_ambiguous (cache : W →ₗ[Bit] V) (m : ℕ)
    (extra : W →ₗ[Bit] (Fin m → Bit))
    (h : m < finrank Bit W - finrank Bit (LinearMap.range cache)) :
    ∃ w : W, w ≠ 0 ∧ cache w = 0 ∧ extra w = 0 := by
  let K := LinearMap.ker cache
  let f := extra.comp K.subtype
  have hlt : finrank Bit (Fin m → Bit) < finrank Bit K := by
    simpa [K, cache_deficit, finrank_pi_fintype] using h
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  exact ⟨u, fun hz => hn (Subtype.ext hz), u.property, hu⟩

def point (S : Submodule Bit (X → Bit)) (x : X) : S →ₗ[Bit] Bit :=
  (LinearMap.proj x).comp S.subtype

def readAt (S : Submodule Bit (X → Bit)) {c : ℕ} (a : Fin c → X) :
    S →ₗ[Bit] (Fin c → Bit) := LinearMap.pi (fun i => point S (a i))

/-- Concrete original port: rows are named input evaluations of a single fixed
residual function; cached names may repeat or be linearly dependent. -/
theorem point_cache_exact (S : Submodule Bit (X → Bit)) [FiniteDimensional Bit S]
    {c : ℕ} (a : Fin c → X) :
    let d := finrank Bit S - finrank Bit (LinearMap.range (readAt S a))
    (∃ qs : List X, qs.length = d ∧ ∀ w : S,
      (∀ i, (w : X → Bit) (a i) = 0) → (∀ x ∈ qs, (w : X → Bit) x = 0) → w = 0) ∧
    (∀ (m : ℕ) (b : Fin m → X), m < d → ∃ w : S, w ≠ 0 ∧
      (∀ i, (w : X → Bit) (a i) = 0) ∧ (∀ i, (w : X → Bit) (b i) = 0)) := by
  constructor
  · have hs : ∀ w : S, (∀ x, point S x w = 0) → w = 0 :=
      fun w hw => Subtype.ext (funext hw)
    obtain ⟨qs,hc,ht⟩ := enough_named_rows (readAt S a) (point S) hs
    exact ⟨qs,hc,fun w ha hb => ht w (funext ha) hb⟩
  · intro m b hm
    obtain ⟨w,hn,ha,hb⟩ := short_transcript_ambiguous (readAt S a) m (readAt S b) hm
    exact ⟨w,hn,congrFun ha,congrFun hb⟩

end GSD.B26.CachedResidualRank
