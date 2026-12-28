namespace CSC16.GroundingGauge

abbrev Law := Bool → Bool → Bool
def relabel (f : Law) : Law := fun u v => f (!u) (!v)

theorem pairs_alias (f : Law) (x y : Bool) :
    relabel f (!x) (!y) = f x y := by simp [relabel]

theorem any_prefix_separates (f : Law) (j : Bool)
    (h : f false j ≠ f true j) (a b : Bool) :
    f (f a b) j ≠ relabel f (relabel f (!a) (!b)) (!j) := by
  rw [pairs_alias]
  simp only [relabel, Bool.not_not]
  cases f a b with
  | false => exact h
  | true => exact Ne.symm h

def rest (f : Law) (last : Bool) : List Bool → Bool
  | [] => last
  | b :: bs => rest f (f last b) bs

theorem projection_alias (w : Bool) (tail : List Bool) :
    rest (fun _ y => y) w tail =
    rest (fun _ y => !y) w (tail.map Bool.not) := by
  induction tail generalizing w with
  | nil => rfl
  | cons a as ih => simpa only [rest, List.map_cons, Bool.not_not] using ih a

theorem all_composites_alias (a b : Bool) (tail : List Bool) :
    rest (fun _ y => y) ((fun (_ y : Bool) => y) a b) tail =
    rest (fun _ y => !y) ((fun (_ y : Bool) => !y) (!a) (!b)) (tail.map Bool.not) := by
  simpa using projection_alias b tail

end CSC16.GroundingGauge
