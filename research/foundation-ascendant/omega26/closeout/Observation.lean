import Init
namespace Observation
variable {X A Y : Type}
variable (next : A → X → X) (out : A → X → Y) (fee : A → X → Nat)

def trace (x : X) : List A → List (Y × Nat)
  | [] => []
  | a :: w => (out a x,fee a x) :: trace (next a x) w

def Same (x y : X) := ∀ w, trace next out fee x w = trace next out fee y w

theorem lawful (x y : X) (h : Same next out fee x y) (a : A) :
    out a x = out a y ∧ fee a x = fee a y ∧ Same next out fee (next a x) (next a y) := by
  have h0 := h [a]
  simp only [trace,List.cons.injEq,Prod.mk.injEq] at h0
  refine ⟨h0.1.1,h0.1.2,fun w => ?_⟩
  exact (List.cons.inj (h (a::w))).2

theorem coarsest (R : X → X → Prop)
    (h : ∀ x y, R x y → ∀ a, out a x = out a y ∧ fee a x = fee a y ∧ R (next a x) (next a y))
    (x y : X) (r : R x y) : Same next out fee x y := by
  intro w
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨o,c,p⟩ := h x y r a
    rw [trace,trace,o,c,ih _ _ p]

variable {W Z : Type} (price : W → Nat) (readout : W → X → Y)
def Q (b : Nat) (x y : X) := ∀ w, price w ≤ b → readout w x = readout w y

theorem nested {b c : Nat} (le : b ≤ c) (x y : X) (h : Q price readout c x y) :
    Q price readout b x y := fun w hw => h w (Nat.le_trans hw le)

theorem retain (b : Nat) (encode : X → Z) (decode : Z → W → Y)
    (works : ∀ x w, price w ≤ b → decode (encode x) w = readout w x)
    (x y : X) (eq : encode x = encode y) : Q price readout b x y := by
  intro w hw
  rw [← works x w hw,← works y w hw,eq]

theorem sufficient (b : Nat) (encode : X → Z) (rep : Z → X)
    (sound : ∀ x, Q price readout b (rep (encode x)) x) :
    ∃ decode : Z → W → Y, ∀ x w, price w ≤ b → decode (encode x) w = readout w x :=
  ⟨fun z w => readout w (rep z),sound⟩

theorem shift (F : X → X) (prepend : W → W) (k : Nat)
    (priceLaw : ∀ w, price (prepend w) ≤ price w + k)
    (suffix : ∀ w x y, readout (prepend w) x = readout (prepend w) y → readout w (F x) = readout w (F y))
    (x y : X) (b : Nat) (eq : Q price readout (b+k) x y) : Q price readout b (F x) (F y) :=
  fun w hw => suffix w x y (eq _ (Nat.le_trans (priceLaw w) (Nat.add_le_add_right hw k)))

#print axioms lawful
#print axioms coarsest
#print axioms nested
#print axioms retain
#print axioms sufficient
#print axioms shift
end Observation

namespace Lift
variable {X A V : Type}
variable (go : A → X → X) (charge : A → X → Nat) (act : A → V → V)
def spend (x : X) : List A → Nat
  | [] => 0
  | a::w => charge a x + spend (go a x) w

def run {S : Type} (step : A → S → S) (x : S) : List A → S
  | [] => x
  | a::w => run step (step a x) w

theorem words (B : Nat) (member : Nat → X → V → Prop)
    (proj : V → X) (good : ∀ t x y, member t x y → proj y = x)
    (move : ∀ t x y a, member t x y → t+charge a x ≤ B →
      member (t+charge a x) (go a x) (act a y))
    (w : List A) (t : Nat) (x : X) (y : V) (start : member t x y)
    (budget : t+spend go charge x w ≤ B) : proj (run act y w) = run go x w := by
  induction w generalizing t x y with
  | nil => exact good _ _ _ start
  | cons a w ih =>
    rw [spend] at budget
    exact ih _ _ _ (move t x y a start (by omega)) (by omega)
#print axioms words
end Lift
