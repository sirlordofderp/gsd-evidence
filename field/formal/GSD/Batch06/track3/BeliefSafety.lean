import Mathlib.Data.Set.Lattice

namespace GSD6.Stem55
variable {X C A Y : Type*}
/-- Post(s,c,a,y) returns the full support of a licensed successor branch. -/
structure Game (X C A Y : Type*) where
  safe : X → Prop
  cue : Set X → C → Prop
  allowed : X → C → A → Prop
  post : Set X → C → A → Y → Set X

def Good (g : Game X C A Y) (S : Set (Set X)) (B : Set X) : Prop :=
  (∀ x ∈ B, g.safe x) ∧ ∀ c, g.cue B c → ∃ a,
  (∀ x ∈ B, g.allowed x c a) ∧
  ∀ y, (g.post B c a y).Nonempty → g.post B c a y ∈ S

def Win (g : Game X C A Y) : Set (Set X) := {B | ∃ S : Set (Set X),
  B ∈ S ∧ ∀ B ∈ S, Good g S B}

theorem good_mono (g : Game X C A Y) {S U : Set (Set X)} (hs : S ⊆ U) {B : Set X} :
    Good g S B → Good g U B := by
  rintro ⟨safe,can⟩
  refine ⟨safe,fun c hc => ?_⟩
  obtain ⟨a,ha,hy⟩ := can c hc
  exact ⟨a,ha,fun y h => hs (hy y h)⟩

theorem greatest_fixed (g : Game X C A Y) :
    (∀ B, B ∈ Win g ↔ Good g (Win g) B) ∧
    (∀ S : Set (Set X), (∀ B ∈ S, Good g S B) → S ⊆ Win g) := by
  have greatest : ∀ S : Set (Set X), (∀ B ∈ S, Good g S B) → S ⊆ Win g :=
    fun S h _ hb => ⟨S,hb,h⟩
  have sound {B} (h : B ∈ Win g) : Good g (Win g) B := by
    obtain ⟨S,hm,hg⟩ := h
    exact good_mono g (greatest S hg) (hg _ hm)
  refine ⟨fun B => ⟨sound,fun h => ?_⟩,greatest⟩
  let U : Set (Set X) := {D | Good g (Win g) D}
  have hle : Win g ⊆ U := fun _ hm => sound hm
  exact greatest U (fun _ hD => good_mono g hle hD) h

/-- A total policy may have arbitrary values on never-visited, inadmissible cues. -/
inductive Visited (g : Game X C A Y) (start : Set X) (p : Set X → C → A) : Set X → Prop
  | start : Visited g start p start
  | step {B c} (h : Visited g start p B) (hc : g.cue B c) (y : Y)
      (hy : (g.post B c (p B c) y).Nonempty) : Visited g start p (g.post B c (p B c) y)

theorem win_iff_policy [Nonempty A] (g : Game X C A Y) (B : Set X) :
    B ∈ Win g ↔ ∃ p : Set X → C → A, ∀ D, Visited g B p D →
      (∀ x ∈ D, g.safe x) ∧
      (∀ c, g.cue D c → ∀ x ∈ D, g.allowed x c (p D c)) := by
  classical
  constructor
  · intro hw
    have f := (greatest_fixed g).1
    let witness (D : Set X) (c : C) (h : D ∈ Win g ∧ g.cue D c) :=
      ((f D).mp h.1).2 c h.2
    let p (D : Set X) (c : C) := if h : D ∈ Win g ∧ g.cue D c then
      Classical.choose (witness D c h) else Classical.arbitrary A
    have spec D c (h : D ∈ Win g ∧ g.cue D c) :
        (∀ x ∈ D, g.allowed x c (p D c)) ∧
        ∀ y, (g.post D c (p D c) y).Nonempty → g.post D c (p D c) y ∈ Win g := by
      simpa only [p,dif_pos h] using Classical.choose_spec (witness D c h)
    refine ⟨p,fun D visit => ?_⟩
    have hD : D ∈ Win g := by
      induction visit with
      | start => exact hw
      | step _ hc y hy ih => exact (spec _ _ ⟨ih,hc⟩).2 y hy
    exact ⟨((f D).mp hD).1,fun c hc => (spec _ c ⟨hD,hc⟩).1⟩
  · rintro ⟨p,hp⟩
    refine ⟨Visited g B p,Visited.start,?_⟩
    intro D hD
    exact ⟨(hp D hD).1,fun c hc =>
      ⟨p D c,(hp D hD).2 c hc,fun y hy => Visited.step hD hc y hy⟩⟩

theorem local_not_uniform :
    (∀ x : Bool, ∃ a : Bool, x = a) ∧ ¬ (∃ a : Bool, ∀ x : Bool, x = a) := by
  refine ⟨fun x => ⟨x,rfl⟩,?_⟩
  rintro ⟨a,h⟩
  exact Bool.noConfusion ((h false).trans (h true).symm)

end GSD6.Stem55
#print axioms GSD6.Stem55.good_mono
#print axioms GSD6.Stem55.greatest_fixed
#print axioms GSD6.Stem55.win_iff_policy
#print axioms GSD6.Stem55.local_not_uniform
