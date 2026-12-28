import Mathlib.LinearAlgebra.Basic

namespace GSD6.Gen129
/-- Calibrated modes may have different state spaces; decode on realized records.
    This grants no query of the hidden mode to the decoder. -/
theorem task_decoder_iff {I R Y : Type*} {X : I → Type*}
    (obs : ∀ i, X i → R) (target : ∀ i, X i → Y) :
    (∃ d : {r : R // ∃ i x, obs i x = r} → Y,
      ∀ i x, d ⟨obs i x,⟨i,x,rfl⟩⟩ = target i x) ↔
    ∀ i j x y, obs i x = obs j y → target i x = target j y := by
  classical
  constructor
  · rintro ⟨d,hd⟩ i j x y h
    have e : (⟨obs i x,⟨i,x,rfl⟩⟩ : {r : R // ∃ i x, obs i x = r}) =
        ⟨obs j y,⟨j,y,rfl⟩⟩ := Subtype.ext h
    exact (hd _ _).symm.trans ((congrArg d e).trans (hd _ _))
  · intro consistent
    let mode (r : {r : R // ∃ i x, obs i x = r}) : I := Classical.choose r.property
    let state (r : {r : R // ∃ i x, obs i x = r}) : X (mode r) :=
      Classical.choose (Classical.choose_spec r.property)
    refine ⟨fun r => target (mode r) (state r), ?_⟩
    intro i x
    exact consistent _ _ _ _ (Classical.choose_spec (Classical.choose_spec
      (⟨obs i x,⟨i,x,rfl⟩⟩ : {r : R // ∃ i x, obs i x = r}).property))

/-- R and T are the observation- and target-difference maps on a calibrated
    pair of affine mode coordinate spaces. Offsets are explicit right hand sides. -/
theorem affine_fibre_test {K V R Y : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup R] [Module K R]
    [AddCommGroup Y] [Module K Y] (obs : V →ₗ[K] R) (tgt : V →ₗ[K] Y)
    (b : R) (c : Y) (p : V) (hp : obs p = b) :
    (∀ x, obs x = b → tgt x = c) ↔ tgt p = c ∧ LinearMap.ker obs ≤ LinearMap.ker tgt := by
  constructor
  · intro h
    refine ⟨h p hp,?_⟩
    intro v hv
    change obs v = 0 at hv
    change tgt v = 0
    have he := h (p+v) (by simp [map_add,hp,hv])
    rw [map_add,h p hp] at he
    exact add_left_cancel (he.trans (add_zero c).symm)
  · rintro ⟨hbase,hker⟩ x hx
    have v : x-p ∈ LinearMap.ker obs := by simp [LinearMap.mem_ker,map_sub,hx,hp]
    have hv := hker v
    change tgt (x-p) = 0 at hv
    rwa [map_sub,sub_eq_zero,hbase] at hv

end GSD6.Gen129
#print axioms GSD6.Gen129.task_decoder_iff
#print axioms GSD6.Gen129.affine_fibre_test
