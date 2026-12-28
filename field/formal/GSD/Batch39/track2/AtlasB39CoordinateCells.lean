import Mathlib.Tactic

/-! BRG-026: exact saturation for finite deterministic coordinate reads. -/
namespace GSD39.CoordinateCells

abbrev Cube (d g : ℕ) := Fin d → Fin g

theorem joint_saturation {X : Type} {d g : ℕ} (read : X → Cube d g)
    [Fintype (Set.range read)] (h : Fintype.card (Set.range read) = g^d) :
    Function.Bijective (Subtype.val : Set.range read → Cube d g) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨Subtype.val_injective, by simpa [Cube, Fintype.card_fun] using h⟩

/-- Trees of depth at most r, including leaves that stop early. -/
inductive Tree (d g : ℕ) (Y : Type) : ℕ → Type
  | stop {r} (y : Y) : Tree d g Y r
  | ask {r} (q : Fin d) (child : Fin g → Tree d g Y r) : Tree d g Y (r+1)

variable {d g r : ℕ} {Y : Type}

def follow : {r : ℕ} → Tree d g Y r → Cube r g → Y
  | _, .stop y, _ => y
  | _, .ask _ child, s => follow (child (s 0)) (Fin.tail s)

def address (a₀ : Fin g) : {r : ℕ} → Tree d g Y r → Cube d g → Cube r g
  | _, .stop _, _ => fun _ => a₀
  | _, .ask q child, x => Fin.cons (x q) (address a₀ (child (x q)) x)

def evaluate : {r : ℕ} → Tree d g Y r → Cube d g → Y
  | _, .stop y, _ => y
  | _, .ask q child, x => evaluate (child (x q)) x

def trace : {r : ℕ} → Tree d g Y r → Cube r g → List (Fin d × Fin g)
  | _, .stop _, _ => []
  | _, .ask q child, s => (q,s 0) :: trace (child (s 0)) (Fin.tail s)

def Agrees (path : List (Fin d × Fin g)) (x : Cube d g) :=
  ∀ p ∈ path, x p.1 = p.2

theorem follows_actual_address (a₀ : Fin g) (t : Tree d g Y r) (x : Cube d g) :
    follow t (address a₀ t x) = evaluate t x := by
  induction t with
  | stop => rfl
  | ask q child ih => simpa [follow, address, evaluate] using ih (x q)

theorem actual_trace_consistent (a₀ : Fin g) (t : Tree d g Y r) (x : Cube d g) :
    Agrees (trace t (address a₀ t x)) x := by
  induction t with
  | stop => simp [trace,Agrees]
  | ask q child ih => simp [trace,address,Agrees]; exact fun j c hp => ih (x q) (j,c) hp

theorem saturated_addresses [Fintype Y] (a₀ : Fin g) (t : Tree d g Y r)
    (n : Fintype.card Y = g^r) (surj : Function.Surjective (evaluate t)) :
    Function.Bijective (follow t) ∧ Function.Surjective (address a₀ t) := by
  have hs : Function.Surjective (follow t) := by
    intro y
    obtain ⟨x,hx⟩ := surj y
    exact ⟨address a₀ t x,(follows_actual_address a₀ t x).trans hx⟩
  have bij : Function.Bijective (follow t) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    exact ⟨hs,by simp [Cube, Fintype.card_fun, n]⟩
  refine ⟨bij,fun s => ?_⟩
  obtain ⟨x,hx⟩ := surj (follow t s)
  exact ⟨x,bij.injective ((follows_actual_address a₀ t x).trans hx)⟩

def Full : {r : ℕ} → Tree d g Y r → Prop
  | r, .stop _ => r = 0
  | _, .ask _ child => ∀ a, Full (child a)

theorem no_early_stop (a b : Fin g) (hab : a ≠ b) (t : Tree d g Y r)
    (inj : Function.Injective (follow t)) : Full t := by
  induction t with
  | @stop k y =>
    cases k with
    | zero => rfl
    | succ k =>
      exact (hab (congrFun (inj (show follow (.stop y : Tree d g Y (k+1))
        (fun _ => a) = follow (.stop y) (fun _ => b) from rfl)) 0)).elim
  | ask q child ih =>
    intro c
    apply ih c
    intro x y hh
    have hc : Fin.cons c x = Fin.cons c y := inj (by simpa [follow] using hh)
    exact congrArg Fin.tail hc

theorem exact_depth (t : Tree d g Y r) (full : Full t) (s : Cube r g) :
    (trace t s).length = r := by
  induction t with
  | stop => exact full.symm
  | ask q child ih => simpa [trace] using congrArg Nat.succ (ih (s 0) (full (s 0)) (Fin.tail s))

theorem trace_describes_fiber (a₀ : Fin g) (t : Tree d g Y r) (full : Full t)
    (s : Cube r g) (x : Cube d g) :
    address a₀ t x = s ↔ Agrees (trace t s) x := by
  constructor
  · intro h; rw [← h]; exact actual_trace_consistent a₀ t x
  · intro h
    induction t with
    | @stop k y =>
      have hk : k = 0 := full
      subst k
      exact Subsingleton.elim _ _
    | ask q child ih =>
      have hx : x q = s 0 := h (q,s 0) (by simp [trace])
      have ht : Agrees (trace (child (s 0)) (Fin.tail s)) x := by
        intro p hp; exact h p (by simp [trace,hp])
      have he := ih (s 0) (full (s 0)) (Fin.tail s) ht
      rw [address, hx, he, Fin.cons_self_tail]

private theorem change_at_read (t : Tree d g Y r) (s : Cube r g)
    {q : Fin d} (b : Fin g) (h : q ∈ (trace t s).map Prod.fst) :
    ∃ w, (q,b) ∈ trace t w := by
  induction t with
  | stop => simp [trace] at h
  | ask p child ih =>
    by_cases hp : q = p
    · subst p
      exact ⟨Fin.cons b (Fin.tail s), by simp [trace]⟩
    · have hi : q ∈ (trace (child (s 0)) (Fin.tail s)).map Prod.fst := by
        simpa [trace,hp] using h
      obtain ⟨w,hw⟩ := ih (s 0) (Fin.tail s) hi
      exact ⟨Fin.cons (s 0) w,by simp [trace,hw]⟩

theorem no_repeated_reads (a b : Fin g) (hab : a ≠ b) (t : Tree d g Y r)
    (realized : ∀ s, ∃ x, Agrees (trace t s) x) (s : Cube r g) :
    ((trace t s).map Prod.fst).Nodup := by
  induction t with
  | stop => simp [trace]
  | ask q child ih =>
    have child_realized (c : Fin g) (v) : ∃ x, Agrees (trace (child c) v) x := by
      obtain ⟨x,hx⟩ := realized (Fin.cons c v)
      exact ⟨x,fun p hp => hx p (by simp [trace,hp])⟩
    simp only [trace,List.map_cons,List.nodup_cons]
    refine ⟨?_, ih (s 0) (child_realized (s 0)) (Fin.tail s)⟩
    intro his
    let z := if s 0 = a then b else a
    have hn : z ≠ s 0 := by
      dsimp [z]
      by_cases h : s 0 = a
      · rw [if_pos h,h]; exact hab.symm
      · rw [if_neg h]; exact Ne.symm h
    obtain ⟨v,hv⟩ := change_at_read (child (s 0)) (Fin.tail s) z his
    obtain ⟨x,hx⟩ := realized (Fin.cons (s 0) v)
    apply hn
    have hroot : x q = s 0 := hx (q,s 0) (by simp [trace])
    have hnext : x q = z := hx (q,z) (by simp [trace,hv])
    exact hnext.symm.trans hroot

theorem saturated_subcubes [Fintype Y] {a b : Fin g} (hab : a ≠ b)
    (t : Tree d g Y r) (n : Fintype.card Y = g^r)
    (surj : Function.Surjective (evaluate t)) :
    Full t ∧ Function.Bijective (follow t) ∧
      ∀ s, (trace t s).length = r ∧ ((trace t s).map Prod.fst).Nodup ∧
        ∃ x₀, Agrees (trace t s) x₀ ∧
          ∀ x, (evaluate t x = follow t s ↔ Agrees (trace t s) x) := by
  have ⟨bij,addresses⟩ := saturated_addresses a t n surj
  have full := no_early_stop a b hab t bij.injective
  have reps (s : Cube r g) : ∃ x, Agrees (trace t s) x := by
    obtain ⟨x,hx⟩ := addresses s
    exact ⟨x,(trace_describes_fiber a t full s x).mp hx⟩
  refine ⟨full,bij,fun s => ⟨exact_depth t full s,no_repeated_reads a b hab t reps s,?_⟩⟩
  obtain ⟨x₀,h₀⟩ := reps s
  refine ⟨x₀,h₀,fun x => ?_⟩
  rw [← follows_actual_address a t x]
  exact bij.injective.eq_iff.trans (trace_describes_fiber a t full s x)


/-- A saturated joint observation admits each product code. We make no
injectivity claim about raw starts that share the same joint answer. -/
theorem each_joint_code {X : Type} (read : X → Cube d g)
    [Fintype (Set.range read)] (h : Fintype.card (Set.range read) = g^d) :
    Function.Surjective read := by
  intro c
  obtain ⟨x,hx⟩ := (joint_saturation read h).surjective c
  obtain ⟨w,hw⟩ := x.property
  exact ⟨w,hw.trans hx⟩

/-- If joint answers already saturate the code capacity, any separating
encoding is forced to be constant on raw joint-answer fibers. -/
theorem saturated_joint_encoding {X J : Type} [Fintype J]
    (joint : X → J) (enc : X → Cube d g) (surj : Function.Surjective joint)
    (size : Fintype.card J = g^d) (separates : ∀ {x y}, enc x = enc y → joint x = joint y) :
    ∃ e : J ≃ Cube d g, ∀ x, enc x = e (joint x) := by
  classical
  let pick (j : J) := (surj j).choose
  have hp (j : J) : joint (pick j) = j := (surj j).choose_spec
  let c (j : J) := enc (pick j)
  have ci : Function.Injective c := by
    intro i j h
    rw [← hp i, ← hp j]
    exact separates h
  have cj : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨ci,by simpa [Cube,Fintype.card_fun] using size⟩
  let e := Equiv.ofBijective c cj
  refine ⟨e,fun x => ?_⟩
  obtain ⟨j,hj⟩ := cj.surjective (enc x)
  have hj' := separates hj
  rw [hp] at hj'
  exact hj.symm.trans (congrArg e hj')

private def tile (x : Cube 4 2) : Fin 8 :=
  if x 1 = 0 ∧ x 2 = 0 then (if x 0 = 0 then 0 else 1)
  else if x 2 = 1 ∧ x 3 = 0 then (if x 0 = 0 then 2 else 3)
  else if x 1 = 1 ∧ x 3 = 1 then (if x 0 = 0 then 4 else 5)
  else if x 1 = 0 then 6 else 7

private def tilePath (y : Fin 8) : List (Fin 4 × Fin 2) :=
  (![[(0,0),(1,0),(2,0)],[(0,1),(1,0),(2,0)],[(0,0),(2,1),(3,0)],[(0,1),(2,1),(3,0)],
     [(0,0),(1,1),(3,1)],[(0,1),(1,1),(3,1)],[(1,0),(2,1),(3,1)],[(1,1),(2,0),(3,0)]]
    : Fin 8 → List (Fin 4 × Fin 2)) y

private theorem tile_exact : ∀ x y, tile x = y ↔ Agrees (tilePath y) x := by
  unfold Agrees
  decide

private theorem tile_uses_every_direction (q : Fin 4) :
    ∃ x y, tile x = tile y ∧ x q ≠ y q := by
  fin_cases q
  · exact ⟨![0,0,1,1], ![1,0,1,1], by decide⟩
  · exact ⟨![0,0,1,0], ![0,1,1,0], by decide⟩
  · exact ⟨![0,1,0,1], ![0,1,1,1], by decide⟩
  · exact ⟨![0,0,0,0], ![0,0,0,1], by decide⟩

/-- A concrete tiling by eight coordinate edges of the binary four-cube has
no depth-three tree: every possible first coordinate cuts through a tile. -/
theorem tiling_not_sufficient :
    ∃ target : Cube 4 2 → Fin 8, Function.Surjective target ∧
      (∀ y, ∃ path : List (Fin 4 × Fin 2), path.length = 3 ∧ (path.map Prod.fst).Nodup ∧
        ∀ x, target x = y ↔ Agrees path x) ∧
      ¬ ∃ t : Tree 4 2 (Fin 8) 3, evaluate t = target := by
  have hs : Function.Surjective tile := by
    intro y
    fin_cases y
    · exact ⟨![0,0,0,0], by decide⟩
    · exact ⟨![1,0,0,0], by decide⟩
    · exact ⟨![0,0,1,0], by decide⟩
    · exact ⟨![1,0,1,0], by decide⟩
    · exact ⟨![0,1,0,1], by decide⟩
    · exact ⟨![1,1,0,1], by decide⟩
    · exact ⟨![0,0,1,1], by decide⟩
    · exact ⟨![0,1,0,0], by decide⟩
  refine ⟨tile,hs,fun y => ⟨tilePath y, ?_,?_,fun x => tile_exact x y⟩,?_⟩
  · fin_cases y <;> decide
  · fin_cases y <;> decide
  · rintro ⟨t,h⟩
    have ht : Function.Surjective (evaluate t) := h.symm ▸ hs
    have ⟨bij,_⟩ := saturated_addresses (0 : Fin 2) t
      (show Fintype.card (Fin 8) = 2^3 by decide) ht
    cases t with
    | stop y =>
      have hf := no_early_stop (0 : Fin 2) 1 (by decide) (.stop y : Tree 4 2 _ 3) bij.injective
      exact (by decide : (3 : ℕ) ≠ 0) hf
    | ask q children =>
      obtain ⟨x,y,hxy,hd⟩ := tile_uses_every_direction q
      have ev : evaluate (.ask q children) x = evaluate (.ask q children) y := by simpa only [h] using hxy
      have hh := (follows_actual_address 0 (.ask q children) x).trans
        (ev.trans (follows_actual_address 0 (.ask q children) y).symm)
      exact hd (congrFun (bij.injective hh) 0)

end GSD39.CoordinateCells
