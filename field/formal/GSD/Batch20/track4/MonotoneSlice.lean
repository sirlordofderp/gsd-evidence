import Lean

/- Monotone Boolean features on a cube. A slice fixes the coordinates marked
by a Boolean mask. A finite list enumerates all unmarked coordinates. -/
namespace GSD.B20.MonotoneSlice

abbrev Input (I : Type) := I → Bool
def Below {I : Type} (x y : Input I) := ∀ i, x i = true → y i = true
def Mono {I : Type} (f : Input I → Bool) := ∀ x y, Below x y → f x = true → f y = true
def lo {I : Type} (s x : Input I) : Input I := fun i => s i && x i
def hi {I : Type} (s x : Input I) : Input I := fun i => !(s i) || x i
def Relevant {I : Type} (f : Input I → Bool) (i : I) :=
  ∃ x y : Input I, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

/-- A single pair of endpoint observations certifies the label throughout its slice. -/
theorem slice_forced {I : Type} {f : Input I → Bool} (hf : Mono f)
    (s x y : Input I) (agree : ∀ i, s i = true → x i = y i)
    (same : f (lo s x) = f (hi s x)) : f y = f (lo s x) := by
  have lower : Below (lo s x) y := by
    intro i h
    cases v : s i with
    | false => simp [lo, v] at h
    | true => simpa [lo, v, agree i v] using h
  have upper : Below y (hi s x) := by
    intro i h
    cases v : s i with
    | false => simp [hi, v]
    | true => simpa [hi, v, agree i v] using h
  cases e : f (lo s x) with
  | true => exact hf _ _ lower e
  | false =>
    cases ey : f y with
    | false => rfl
    | true => have bad := hf _ _ upper ey; rw [← same, e] at bad; contradiction

/-- This lower-endpoint table is exact precisely when every pair of endpoints
agrees. The test is sound under the external monotonicity promise. -/
theorem endpoint_table_iff {I : Type} {f : Input I → Bool} (hf : Mono f) (s : Input I) :
    (∀ x, f (lo s x) = f (hi s x)) ↔
    (∀ x y, (∀ i, s i = true → x i = y i) → f y = f (lo s x)) := by
  constructor
  · intro h x y gates
    exact slice_forced hf s x y gates (h x)
  · intro h x
    apply Eq.symm
    apply h x
    intro i hs
    simp [hi, hs]

/-- A finite chain of single-coordinate changes cannot change the output
without crossing an actual relevance witness; monotonicity is not needed here. -/
theorem change_has_witness {I : Type} [DecidableEq I] (f : Input I → Bool)
    (keys : List I) (x y : Input I) (outside : ∀ i, i ∉ keys → x i = y i)
    (changed : f x ≠ f y) : ∃ i, i ∈ keys ∧ Relevant f i := by
  induction keys generalizing x with
  | nil =>
    have eq : x = y := funext fun i => outside i (by simp)
    exact False.elim (changed (congrArg f eq))
  | cons i rest ih =>
    let z : Input I := fun j => if j = i then y j else x j
    by_cases step : f x = f z
    · have tail : ∀ j, j ∉ rest → z j = y j := by
        intro j hj
        by_cases eq : j = i
        · simp [z, eq]
        · simp [z, eq, outside j (by simp [eq,hj])]
      obtain ⟨k, hk, proof⟩ := ih z tail (fun eq => changed (step.trans eq))
      exact ⟨k, List.Mem.tail _ hk, proof⟩
    · exact ⟨i, List.Mem.head _, x, z, fun j ne => by simp [z, ne], step⟩

theorem different_endpoints_new_feature {I : Type} [DecidableEq I] (f : Input I → Bool)
    (s x : Input I) (free : List I) (enumerates : ∀ i, i ∈ free ↔ s i = false)
    (different : f (lo s x) ≠ f (hi s x)) : ∃ i, s i = false ∧ Relevant f i := by
  have outside : ∀ i, i ∉ free → lo s x i = hi s x i := by
    intro i notin
    cases v : s i with
    | false => exact False.elim (notin ((enumerates i).mpr v))
    | true => simp [lo, hi, v]
  obtain ⟨i, hi, rel⟩ := change_has_witness f free _ _ outside different
  exact ⟨i, (enumerates i).mp hi, rel⟩

/-- A two-bit mixed-input source passes the empty-mask endpoint test but is
not constant. The endpoints cannot license the monotonicity promise. -/
theorem mixed_input_alias :
    ∃ f : Input Bool → Bool, ¬ Mono f ∧ f (fun _ => false) = f (fun _ => true)
      ∧ ∃ x, f x ≠ f (fun _ => false) := by
  let f : Input Bool → Bool := fun x => x true && !(x false)
  refine ⟨f, ?_, rfl, (fun i => i), ?_⟩
  · intro h
    have wrong := h (fun i => i) (fun _ => true) (fun _ _ => rfl) rfl
    contradiction
  · decide

end GSD.B20.MonotoneSlice
