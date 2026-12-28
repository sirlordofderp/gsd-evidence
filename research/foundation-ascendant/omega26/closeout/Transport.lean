import Init
namespace Transport
-- G represents words acting on the cover, X the visible states and Y the cover.
variable {G X Y : Type} (mul : G → G → G) (inv : G → G)
    (base : X → G → X) (lift : Y → G → Y) (proj : Y → X)

def Relator (n : G) := ∀ x, base x n = x

theorem propagate
    (prod : ∀ y g h, lift (lift y g) h = lift y (mul g h))
    (cancel : ∀ y g, lift (lift y (inv g)) g = y)
    (normal : ∀ g n, Relator base n → Relator base (mul (mul g n) (inv g)))
    (y : Y) (root : ∀ n, Relator base n → lift y n = y)
    (g n : G) (rel : Relator base n) : lift (lift y g) n = lift y g := by
  have h := root _ (normal g n rel)
  rw [← prod,← prod] at h
  exact (cancel (lift (lift y g) n) g).symm.trans (congrArg (fun z => lift z g) h)

theorem fiber
    (prod : ∀ y g h, lift (lift y g) h = lift y (mul g h))
    (cancel : ∀ y g, lift (lift y (inv g)) g = y)
    (cancel' : ∀ y g, lift (lift y g) (inv g) = y)
    (project : ∀ y g, proj (lift y g) = base (proj y) g)
    (y z : Y) (s : G) :
    ((∃ w, lift y w = z) ∧ proj z = base (proj y) s) ↔
    ∃ h, base (proj y) h = proj y ∧ lift (lift y h) s = z := by
  constructor
  · rintro ⟨⟨w,rfl⟩,e⟩
    refine ⟨mul w (inv s),?_,?_⟩
    · rw [← project, ← prod,project,e,← project,← project,cancel']
    · rw [← prod,cancel]
  · rintro ⟨h,fix,eq⟩
    subst z
    exact ⟨⟨mul h s,(prod _ _ _).symm⟩,by rw [project,project,fix]⟩

#print axioms propagate
#print axioms fiber
end Transport
