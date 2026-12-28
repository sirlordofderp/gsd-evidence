import MathlibFibers
import MathlibGreedyCover

namespace UCFH.BinaryCover

abbrev Bit := ZMod 2
variable {V I : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]

theorem bit_nonone_iff_zero (a : Bit) : a ≠ 1 ↔ a = 0 := by
  have h : ∀ a : Bit, a ≠ 1 ↔ a = 0 := by decide
  exact h a

theorem binary_balanced (f : V →ₗ[Bit] Bit) (v : V) (hv : f v = 1) :
    2 * ((Finset.univ : Finset V).filter (fun x => f x = 1)).card =
      (Finset.univ : Finset V).card := by
  letI : Fintype (UCFH.Fibers.Fiber f 0) := by
    unfold UCFH.Fibers.Fiber
    infer_instance
  letI : Fintype (UCFH.Fibers.Fiber f 1) := by
    unfold UCFH.Fibers.Fiber
    infer_instance
  let e : {x : V // ¬ f x = 1} ≃ UCFH.Fibers.Fiber f 0 :=
    { toFun := fun x => ⟨x.1, (bit_nonone_iff_zero (f x.1)).mp x.2⟩
      invFun := fun x => ⟨x.1, (bit_nonone_iff_zero (f x.1)).mpr x.2⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  have hc : Fintype.card {x : V // ¬ f x = 1} =
      Fintype.card (UCFH.Fibers.Fiber f 0) := Fintype.card_congr e
  have hsame := UCFH.Fibers.binary_fiber_balance f v hv
  have hneg := Fintype.card_subtype_compl (fun x : V => f x = 1)
  change Fintype.card {x : V // f x = 0} =
    Fintype.card {x : V // f x = 1} at hsame
  have hcard : Fintype.card {x : V // f x = 1} =
      ((Finset.univ : Finset V).filter (fun x => f x = 1)).card :=
    Fintype.card_subtype _
  have hle := Fintype.card_subtype_le (fun x : V => f x = 1)
  have he : Fintype.card {x : V // f x = 1} =
      Fintype.card V - Fintype.card {x : V // f x = 1} :=
    hsame.symm.trans (hc.symm.trans hneg)
  rw [← hcard, Finset.card_univ, two_mul]
  calc
    _ = (Fintype.card V - Fintype.card {x : V // f x = 1}) +
        Fintype.card {x : V // f x = 1} := congrArg (fun n => n + _) he
    _ = _ := Nat.sub_add_cancel hle

theorem nonzero_has_hit (f : V →ₗ[Bit] Bit) (hf : f ≠ 0) :
    ∃ v, f v = 1 := by
  by_contra h
  apply hf
  ext v
  have hn : f v ≠ 1 := fun hv => h ⟨v, hv⟩
  simpa using (bit_nonone_iff_zero (f v)).mp hn

theorem binary_short_cover (tests : Finset I) (forms : I → V →ₗ[Bit] Bit)
    (nonzero : ∀ i ∈ tests, forms i ≠ 0) (k : ℕ) (bound : tests.card < 2^k) :
    ∃ pick : List V, pick.length ≤ k ∧
      (∀ i ∈ tests, ∃ x ∈ pick, forms i x = 1) := by
  have hn : (Finset.univ : Finset V).Nonempty := ⟨0, Finset.mem_univ _⟩
  have bal : ∀ i ∈ tests,
      2 * ((Finset.univ : Finset V).filter (fun x => forms i x = 1)).card =
        (Finset.univ : Finset V).card := by
    intro i hi
    obtain ⟨v, hv⟩ := nonzero_has_hit (forms i) (nonzero i hi)
    exact binary_balanced (forms i) v hv
  obtain ⟨pick, hk, _, hc⟩ := UCFH.Coverage.balanced_short_cover
    (fun x i => forms i x = 1) Finset.univ tests k hn bal bound
  exact ⟨pick, hk, hc⟩

#print axioms bit_nonone_iff_zero
#print axioms binary_balanced
#print axioms nonzero_has_hit
#print axioms binary_short_cover

end UCFH.BinaryCover
