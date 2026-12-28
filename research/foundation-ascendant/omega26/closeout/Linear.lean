import Rows

namespace Envelope
open Resource
variable {V : Type}
abbrev Prep (V : Type) := V → Nat
abbrev Cost (V : Type) := Prep V → Nat

def additive (f : Cost V) := ∀ m n, f (fun x => m x + n x) = f m + f n
def supports (F : Cost V) := ∀ m, ∃ f : Cost V,
  additive f ∧ (∀ n, f n ≤ F n) ∧ f m = F m

theorem base (x : V) : supports (fun m => m x) :=
  fun _ => ⟨fun n => n x,fun _ _ => rfl,fun _ => Nat.le_refl _,rfl⟩

theorem plus {F G : Cost V} (h : supports F) (k : supports G) :
    supports (fun m => F m + G m) := by
  intro m
  obtain ⟨f,hf,bf,ef⟩ := h m
  obtain ⟨g,hg,bg,eg⟩ := k m
  refine ⟨fun n => f n + g n,?_,fun n => Nat.add_le_add (bf n) (bg n),by simp [ef,eg]⟩
  intro u v
  simp only [hf u v,hg u v]
  omega

theorem maximum {F G : Cost V} (h : supports F) (k : supports G) :
    supports (fun m => max (F m) (G m)) := by
  intro m
  by_cases e : F m ≤ G m
  · obtain ⟨g,hg,bg,eg⟩ := k m
    exact ⟨g,hg,fun n => Nat.le_trans (bg n) (Nat.le_max_right _ _),by simp [eg,e]⟩
  · obtain ⟨f,hf,bf,ef⟩ := h m
    exact ⟨f,hf,fun n => Nat.le_trans (bf n) (Nat.le_max_left _ _),by dsimp; omega⟩

theorem aggregate (F : Prep V → V → Nat)
    (h : ∀ x, supports (fun m => F m x)) (r : List V) :
    supports (fun m => weight (F m) r) := by
  induction r with
  | nil => exact fun _ => ⟨fun _ => 0,fun _ _ => rfl,fun _ => Nat.le_refl _,rfl⟩
  | cons x r ih => exact plus (h x) ih

theorem iterate (R : V → List (List V)) (t : Nat) (x : V) :
    supports (fun m => iter m R t x) := by
  induction t generalizing x with
  | zero => exact base x
  | succ t ih =>
    suffices ∀ rs, supports (fun m => best (m x) (iter m R t) rs) from this (R x)
    intro rs
    induction rs with
    | nil => exact base x
    | cons r rs inner => exact maximum (aggregate (fun m => iter m R t) ih r) inner

theorem total (R : V → List (List V)) (t : Nat) (vs : List V) :
    supports (fun m => weight (iter m R t) vs) :=
  aggregate (fun m => iter m R t) (iterate R t) vs

theorem shared {F : Cost V} (h : supports F) (m n : Prep V) :
    let both := fun z => m z + n z
    max (F m) (F n) ≤ F both ∧ F both ≤ F m + F n ∧
    (F both = F m + F n ↔ ∃ f : Cost V, additive f ∧
      (∀ u, f u ≤ F u) ∧ f m = F m ∧ f n = F n) := by
  intro both
  obtain ⟨f,hf,bf,ef⟩ := h both
  obtain ⟨g,hg,bg,eg⟩ := h m
  obtain ⟨j,hj,bj,ej⟩ := h n
  have fm := bf m
  have fn := bf n
  have fe : f m + f n = F both := (hf m n).symm.trans ef
  have ge : g m + g n ≤ F both := Nat.le_trans (Nat.le_of_eq (hg m n).symm) (bg both)
  have je : j m + j n ≤ F both := Nat.le_trans (Nat.le_of_eq (hj m n).symm) (bj both)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro e; exact ⟨f,hf,bf,by omega,by omega⟩
  · rintro ⟨k,hk,bk,km,kn⟩
    have e : k m + k n ≤ F both := Nat.le_trans (Nat.le_of_eq (hk m n).symm) (bk both)
    omega

#print axioms iterate
#print axioms total
#print axioms shared
end Envelope
