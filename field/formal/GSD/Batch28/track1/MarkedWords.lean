import Init

/-! Historical bridge registry BRG-001 through BRG-005. Total named unary
actions, preparation names, individually typed terminal tests, all finite words.
Execution order is left to right. No extra observations or control ports. -/
namespace GSD28.MarkedWords
variable {A X P E : Type} {Y : E → Type}

def Run (s : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => Run s w (s a x)

theorem word_nil (s : A → X → X) : Run s [] = id := rfl

theorem word_append (s : A → X → X) (u v : List A) (x : X) :
    Run s (u ++ v) x = Run s v (Run s u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (s a x)

def SameMap (s : A → X → X) : Setoid (List A) where
  r u v := Run s u = Run s v
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def imageAction (s : A → X → X) : Quotient (SameMap s) → X → X :=
  Quotient.lift (Run s) (fun _ _ h => h)

theorem faithful_image (s : A → X → X) :
    (∀ q r, imageAction s q = imageAction s r → q = r) ∧
    (∀ f, (∃ q, imageAction s q = f) ↔ ∃ w, Run s w = f) := by
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro u v h
    exact Quotient.sound h
  · intro f
    constructor
    · intro ⟨q,h⟩
      obtain ⟨w,rfl⟩ := Quotient.exists_rep q
      exact ⟨w,h⟩
    · intro ⟨w,h⟩
      exact ⟨Quotient.mk _ w,h⟩

theorem append_respects_map (s : A → X → X) {u u' v v' : List A}
    (hu : Run s u = Run s u') (hv : Run s v = Run s v') :
    Run s (u ++ v) = Run s (u' ++ v') := by
  funext x; rw [word_append, word_append, hu, hv]

def wordProduct (s : A → X → X) : Quotient (SameMap s) → Quotient (SameMap s) → Quotient (SameMap s) :=
  Quotient.lift₂ (fun u v => Quotient.mk _ (u ++ v))
    (fun _ _ _ _ hu hv => Quotient.sound (append_respects_map s hu hv))

theorem image_product_and_unit (s : A → X → X) :
    (∀ q r x, imageAction s (wordProduct s q r) x = imageAction s r (imageAction s q x)) ∧
    (∀ q, wordProduct s (Quotient.mk _ []) q = q ∧ wordProduct s q (Quotient.mk _ []) = q) ∧
    (∀ q r t, wordProduct s (wordProduct s q r) t = wordProduct s q (wordProduct s r t)) := by
  refine ⟨?_,?_,?_⟩
  · intro q r; exact Quotient.inductionOn₂ q r (word_append s)
  · intro q
    obtain ⟨w,rfl⟩ := Quotient.exists_rep q
    exact ⟨rfl,congrArg (Quotient.mk (SameMap s)) (List.append_nil w)⟩
  · intro q r t
    obtain ⟨u,rfl⟩ := Quotient.exists_rep q
    obtain ⟨v,rfl⟩ := Quotient.exists_rep r
    obtain ⟨w,rfl⟩ := Quotient.exists_rep t
    exact congrArg (Quotient.mk (SameMap s)) (List.append_assoc u v w)

private theorem idle (w : List A) (x : X) : Run (fun (_ : A) z => z) w x = x := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Two primitive spellings versus one, and two different assigned costs,
are compatible with the very same singleton transformation image. -/
theorem image_forgets_presentation :
    (∀ f : Bool → Bool,
      (∃ w : List Bool, Run (fun _ x => x) w = f) ↔
      (∃ v : List Unit, Run (fun _ x => x) v = f)) ∧
    (Run (fun (_ : Bool) (x : Bool) => x) [false] =
      Run (fun (_ : Bool) (x : Bool) => x) [true]) ∧
    ((fun b : Bool => if b then 1 else 2) false ≠ (fun b : Bool => if b then 1 else 2) true) := by
  refine ⟨?_, rfl, by decide⟩
  intro f
  constructor <;> intro ⟨w,h⟩ <;> refine ⟨[],?_⟩ <;> rw [← h] <;> funext x <;> exact (idle w x).symm

def future (s : A → X → X) (o : (e : E) → X → Y e) (x : X) (w : List A) (e : E) :=
  o e (Run s w x)

def marked (s : A → X → X) (i : P → X) (o : (e : E) → X → Y e) (p : P) :=
  future s o (i p)

def agree (s : A → X → X) (o : (e : E) → X → Y e) : Setoid X where
  r x z := future s o x = future s o z
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem interface_response (s : A → X → X) (i : P → X) (o : (e : E) → X → Y e)
    (p : P) (w : List A) (e : E) : marked s i o p w e = o e (Run s w (i p)) := rfl

theorem agreeing_iff (s : A → X → X) (o : (e : E) → X → Y e) (x z : X) :
    (agree s o).r x z ↔ ∀ w e, o e (Run s w x) = o e (Run s w z) :=
  ⟨fun h w e => congrFun (congrFun h w) e, fun h => funext fun w => funext (h w)⟩

theorem marks_change_classes :
    (∀ x z : Bool, (agree (fun (_ : Unit) b => b) (Y := fun _ : Unit => Bool)
      (fun _ _ => false)).r x z) ∧
    (∀ x z : Bool, (agree (fun (_ : Unit) b => b) (Y := fun _ : Unit => Bool)
      (fun _ b => b)).r x z ↔ x = z) := by
  constructor
  · intro _ _; rfl
  · intro x z; constructor
    · intro h; exact congrFun (congrFun h []) ()
    · intro h; cases h; rfl

theorem stable_and_read (s : A → X → X) (o : (e : E) → X → Y e) {x z}
    (h : (agree s o).r x z) :
    (∀ a, (agree s o).r (s a x) (s a z)) ∧ (∀ e, o e x = o e z) := by
  refine ⟨fun a => funext fun w => funext fun e => ?_, fun e => congrFun (congrFun h []) e⟩
  exact congrFun (congrFun h (a :: w)) e

theorem coarsest_stable (s : A → X → X) (o : (e : E) → X → Y e) (R : Setoid X)
    (step : ∀ a x z, R.r x z → R.r (s a x) (s a z))
    (read : ∀ x z, R.r x z → ∀ e, o e x = o e z) {x z} (h : R.r x z) :
    (agree s o).r x z := by
  apply (agreeing_iff ..).2
  intro w
  induction w generalizing x z with
  | nil => exact read x z h
  | cons a _ ih => exact ih (step a x z h)

/-- Even every post-processing of the depth-zero readout agrees on the pair;
after one application the first coordinates differ. -/
theorem depth_zero_unstable :
    (∀ {Z : Type} (g : Bool → Z), g (false,false).1 = g (false,true).1) ∧
    (future (fun (_ : Unit) (b : Bool × Bool) => (b.2,b.1))
      (Y := fun _ : Unit => Bool) (fun _ b => b.1) (false,false) [()] () ≠
     future (fun (_ : Unit) (b : Bool × Bool) => (b.2,b.1))
      (Y := fun _ : Unit => Bool) (fun _ b => b.1) (false,true) [()] ()) :=
  ⟨fun _ => rfl, by decide⟩

abbrev Q (s : A → X → X) (o : (e : E) → X → Y e) := Quotient (agree s o)
abbrev cls (s : A → X → X) (o : (e : E) → X → Y e) (x : X) : Q s o := Quotient.mk _ x

def qstep (s : A → X → X) (o : (e : E) → X → Y e) (a : A) : Q s o → Q s o :=
  Quotient.lift (fun x => cls s o (s a x))
    (fun _ _ h => Quotient.sound ((stable_and_read s o h).1 a))

def qread (s : A → X → X) (o : (e : E) → X → Y e) (e : E) : Q s o → Y e :=
  Quotient.lift (o e) (fun _ _ h => (stable_and_read s o h).2 e)

theorem forced_quotient (s : A → X → X) (o : (e : E) → X → Y e)
    (t : A → Q s o → Q s o) (b : (e : E) → Q s o → Y e) :
    (t = qstep s o ∧ b = qread s o) ↔
    ((∀ a x, t a (cls s o x) = cls s o (s a x)) ∧
     (∀ e x, b e (cls s o x) = o e x)) := by
  constructor
  · intro ⟨h,k⟩; rw [h,k]; exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · intro ⟨ht,hb⟩
    exact ⟨funext fun a => funext fun q => Quotient.inductionOn q (ht a),
      funext fun e => funext fun q => Quotient.inductionOn q (hb e)⟩

theorem word_descends (s : A → X → X) (o : (e : E) → X → Y e) (w : List A) (x : X) :
    Run (qstep s o) w (cls s o x) = cls s o (Run s w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a _ ih => exact ih (s a x)

theorem quotient_separates (s : A → X → X) (o : (e : E) → X → Y e)
    (q r : Q s o) (ne : q ≠ r) :
    ∃ w e, future (qstep s o) (qread s o) q w e ≠ future (qstep s o) (qread s o) r w e := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  obtain ⟨z,rfl⟩ := Quotient.exists_rep r
  apply Classical.byContradiction
  intro h
  apply ne
  apply Quotient.sound
  apply (agreeing_iff ..).2
  intro w e
  apply Classical.byContradiction
  intro n
  apply h
  refine ⟨w,e,?_⟩
  simpa only [future,word_descends] using n

/-- The trivial marked one-state machine is the quotient of a two-state
flip with constant readout. No choice of a state intertwines its loop:
in particular an inverse simulation cannot in general be constructed. -/
theorem no_reverse_lift :
    (∀ x z : Bool, (agree (fun (_ : Unit) b => !b) (Y := fun _ : Unit => Bool)
      (fun _ _ => false)).r x z) ∧
    ¬ ∃ lift : Unit → Bool, ∀ u, lift u = !(lift u) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro ⟨l,h⟩
  have h' := h ()
  generalize l () = b at h'
  cases b <;> contradiction


/- Reachable one-sided rows with *all* preparation and test names.
An arbitrary response table, not a previously supplied machine, is the input. -/
abbrev Data (A P E : Type) (Y : E → Type) := P → List A → (e : E) → Y e
variable (χ : Data A P E Y)

def row (p : P) (w v : List A) (e : E) := χ p (w ++ v) e
abbrev Rows := {f : List A → (e : E) → Y e // ∃ p w, row χ p w = f}
def gen (p : P) (w : List A) : Rows χ := ⟨row χ p w,p,w,rfl⟩

def shift (a : A) (r : Rows χ) : Rows χ :=
  ⟨fun v e => r.val (a::v) e, by
    obtain ⟨p,w,h⟩ := r.property
    refine ⟨p,w ++ [a],?_⟩
    funext v e
    rw [← h]
    simp only [row,List.append_assoc,List.singleton_append]⟩

def readEmpty (e : E) (r : Rows χ) := r.val [] e

theorem shift_at_word (p : P) (w : List A) (a : A) :
    shift χ a (gen χ p w) = gen χ p (w ++ [a]) := by
  apply Subtype.eq
  funext v e
  simp only [shift,gen,row,List.append_assoc,List.singleton_append]

theorem row_runs (p : P) (u v : List A) :
    Run (shift χ) v (gen χ p u) = gen χ p (u ++ v) := by
  induction v generalizing u with
  | nil => rw [List.append_nil]; rfl
  | cons a _ ih =>
    change Run (shift χ) _ (shift χ a (gen χ p u)) = _
    rw [shift_at_word, ih,List.append_assoc,List.singleton_append]

structure Machine (A P E : Type) (Y : E → Type) (U : Type) where
  step : A → U → U
  start : P → U
  obs : (e : E) → U → Y e

def Exact {U : Type} (m : Machine A P E Y U) := ∀ p w e, marked m.step m.start m.obs p w e = χ p w e
def Reach {U : Type} (m : Machine A P E Y U) := ∀ x, ∃ p w, Run m.step w (m.start p) = x
def Sep {U : Type} (m : Machine A P E Y U) := ∀ x z, (agree m.step m.obs).r x z → x = z

def canonical : Machine A P E Y (Rows χ) := ⟨shift χ,fun p => gen χ p [],readEmpty χ⟩

theorem canonical_realizes : Exact χ (canonical χ) ∧ Reach (canonical χ) ∧ Sep (canonical χ) := by
  constructor
  · intro p w e
    change readEmpty χ e (Run (shift χ) w (gen χ p [])) = _
    rw [row_runs]; simp only [readEmpty,gen,row,List.nil_append,List.append_nil]
  constructor
  · intro x
    obtain ⟨p,w,h⟩ := x.property
    refine ⟨p,w,?_⟩
    change Run (shift χ) w (gen χ p []) = x
    rw [row_runs]; exact Subtype.eq h
  · intro x z h
    obtain ⟨p,w,hx⟩ := x.property
    obtain ⟨p',w',hz⟩ := z.property
    have ex : gen χ p w = x := Subtype.eq hx
    have ez : gen χ p' w' = z := Subtype.eq hz
    subst x; subst z
    apply Subtype.eq; funext v e
    have hh := congrFun (congrFun h v) e
    change readEmpty χ e (Run (shift χ) v (gen χ p w)) =
      readEmpty χ e (Run (shift χ) v (gen χ p' w')) at hh
    rw [row_runs,row_runs] at hh
    simpa only [readEmpty,gen,row,List.append_nil] using hh

variable {U : Type} (m : Machine A P E Y U)

theorem reached_future (ok : Exact χ m) (p : P) (w : List A) :
    future m.step m.obs (Run m.step w (m.start p)) = row χ p w := by
  funext v e
  change m.obs e (Run m.step v (Run m.step w (m.start p))) = _
  rw [← word_append]
  exact ok p (w++v) e

def toRows (ok : Exact χ m) (reach : Reach m) (x : U) : Rows χ :=
  ⟨future m.step m.obs x, by
    obtain ⟨p,w,h⟩ := reach x
    exact ⟨p,w,h ▸ (reached_future χ m ok p w).symm⟩⟩

theorem marked_factor (ok : Exact χ m) (reach : Reach m) :
    (∀ p, toRows χ m ok reach (m.start p) = gen χ p []) ∧
    (∀ a x, toRows χ m ok reach (m.step a x) = shift χ a (toRows χ m ok reach x)) ∧
    (∀ e x, readEmpty χ e (toRows χ m ok reach x) = m.obs e x) := by
  exact ⟨fun p => Subtype.eq (reached_future χ m ok p []),fun _ _ => rfl,fun _ _ => rfl⟩

theorem onto_and_injective_iff (ok : Exact χ m) (reach : Reach m) :
    (∀ r : Rows χ, ∃ x, toRows χ m ok reach x = r) ∧
    ((∀ x z, toRows χ m ok reach x = toRows χ m ok reach z → x = z) ↔ Sep m) := by
  constructor
  · intro r
    obtain ⟨p,w,h⟩ := r.property
    exact ⟨Run m.step w (m.start p),Subtype.eq ((reached_future χ m ok p w).trans h)⟩
  · exact ⟨fun hi x z h => hi x z (Subtype.eq h),fun hs x z h => hs x z (congrArg Subtype.val h)⟩

/-- On reachable states a map preserving named starts and updates is
completely forced. In the separated case the forced map is a marked
bijection by the previous two theorems, i.e. a marked isomorphism. -/
theorem unique_marked_factor (ok : Exact χ m) (reach : Reach m) (g : U → Rows χ)
    (hs : ∀ p, g (m.start p) = gen χ p [])
    (hu : ∀ a x, g (m.step a x) = shift χ a (g x)) : g = toRows χ m ok reach := by
  have morph : ∀ w x, g (Run m.step w x) = Run (shift χ) w (g x) := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons a _ ih =>
      intro x
      change g (Run m.step _ (m.step a x)) = Run (shift χ) _ (shift χ a (g x))
      rw [ih,hu]
  funext x
  obtain ⟨p,w,rfl⟩ := reach x
  rw [morph,hs,row_runs]
  exact Subtype.eq (reached_future χ m ok p w).symm

/-- Finite means admitting an injection into some Fin n (including n=0).
Realizers need not be reachable for the forward direction: pick one reached
state realizing each row. Construction in the reverse direction is canonical. -/
def FiniteCarrier (T : Type) := ∃ n, ∃ f : T → Fin n, ∀ x y, f x = f y → x = y

theorem finite_realization_iff :
    (∃ (T : Type) (M : Machine A P E Y T), FiniteCarrier T ∧ Exact χ M) ↔
    FiniteCarrier (Rows χ) := by
  constructor
  · intro ⟨T,M,⟨n,f,hf⟩,ok⟩
    have rep : ∀ r : Rows χ, ∃ x : T, future M.step M.obs x = r.val := by
      intro r; obtain ⟨p,w,h⟩ := r.property
      exact ⟨Run M.step w (M.start p),(reached_future χ M ok p w).trans h⟩
    refine ⟨n,(fun r => f (Classical.choose (rep r))),?_⟩
    intro r t eq
    have same := hf _ _ eq
    apply Subtype.eq
    rw [← Classical.choose_spec (rep r),← Classical.choose_spec (rep t),same]
  · intro h; exact ⟨Rows χ,canonical χ,h,(canonical_realizes χ).1⟩



/-- The carrier of reached suffix rows is exactly the effective state
quotient, not a different universal object. The map is forced on classes. -/
def quotientRows (ok : Exact χ m) (reach : Reach m) : Q m.step m.obs → Rows χ :=
  Quotient.lift (toRows χ m ok reach) (fun _ _ h => Subtype.eq h)

theorem quotient_rows_iso (ok : Exact χ m) (reach : Reach m) :
    (∀ r : Rows χ, ∃ q, quotientRows χ m ok reach q = r) ∧
    (∀ q t, quotientRows χ m ok reach q = quotientRows χ m ok reach t → q = t) ∧
    (∀ a q, quotientRows χ m ok reach (qstep m.step m.obs a q) =
      shift χ a (quotientRows χ m ok reach q)) ∧
    (∀ e q, readEmpty χ e (quotientRows χ m ok reach q) = qread m.step m.obs e q) ∧
    (∀ p, quotientRows χ m ok reach (cls m.step m.obs (m.start p)) = gen χ p []) := by
  refine ⟨?_,?_,?_,?_,(marked_factor χ m ok reach).1⟩
  · intro r
    obtain ⟨x,h⟩ := (onto_and_injective_iff χ m ok reach).1 r
    exact ⟨cls m.step m.obs x,h⟩
  · intro q t
    refine Quotient.inductionOn₂ q t ?_
    intro x z h; apply Quotient.sound; exact congrArg Subtype.val h
  · intro a q
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro e q
    exact Quotient.inductionOn q (fun _ => rfl)

/-- Forgetting hidden transitions and fiber sizes is real: a one-state idle
machine, a two-state idle machine and a two-state flip have the identical
constant future table. The two-state machines even differ at a named step. -/
theorem hidden_carriers_and_transitions :
    (∀ (w : List Unit) (x : Bool) (u : Unit),
      future (fun (_ : Unit) (b : Bool) => !b) (Y := fun _ : Unit => Bool)
        (fun _ _ => false) x w () =
      future (fun (_ : Unit) (y : Unit) => y) (Y := fun _ : Unit => Bool)
        (fun _ _ => false) u w () ∧
      future (fun (_ : Unit) (b : Bool) => !b) (Y := fun _ : Unit => Bool)
        (fun _ _ => false) x w () =
      future (fun (_ : Unit) (b : Bool) => b) (Y := fun _ : Unit => Bool)
        (fun _ _ => false) x w ()) ∧
    Run (fun (_ : Unit) (b : Bool) => !b) [()] false ≠
      Run (fun (_ : Unit) (b : Bool) => b) [()] false ∧
    ¬ ∃ g : Bool → Unit, ∀ x y, g x = g y → x = y := by
  refine ⟨fun _ _ _ => ⟨rfl,rfl⟩,by decide,?_⟩
  intro ⟨_, hi⟩
  have bad := hi false true rfl
  contradiction

end GSD28.MarkedWords
