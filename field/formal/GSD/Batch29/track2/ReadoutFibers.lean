import Lean

/- Finite and arbitrary deterministic observations, interpreted on specified common
   histories. Independent-seed statements use a common law, not an assertion that
   two separately sampled runs have identical realized outcomes. -/

namespace GSD29.ReadoutFibers

variable {W H A B R S E Y V : Type}

/-- A history evaluator can be the action of all legal words. Quantification
    is over the SAME histories for all observations in the intersection. -/
def EqRead (run : H → W → W) (read : W → A) (x y : W) : Prop :=
  ∀ h, read (run h x) = read (run h y)

theorem pair_kernel (run : H → W → W) (a : W → A) (b : W → B) (x y : W) :
    EqRead run (fun w => (a w, b w)) x y ↔ EqRead run a x y ∧ EqRead run b x y := by
  constructor
  · intro h
    exact ⟨fun i => congrArg Prod.fst (h i), fun i => congrArg Prod.snd (h i)⟩
  · intro h i
    exact Prod.ext (h.1 i) (h.2 i)

private def pack {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨n*i.val + j.val, by
    rw [Nat.mul_comm n i.val]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val*n))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)⟩

private theorem pack_eq {m n : Nat} (i k : Fin m) (j l : Fin n) :
    pack i j = pack k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have v : n*i.val + j.val = n*k.val + l.val := congrArg Fin.val h
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have d := congrArg (fun x : Nat => x/n) v
    have r := congrArg (fun x : Nat => x%n) v
    simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt,
      Nat.div_eq_of_lt l.isLt, Nat.add_zero] at d
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at r
    exact ⟨Fin.ext d, Fin.ext r⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- If m and n labels classify the two individual signatures exactly, m*n
    labels suffice for the joint signature, with equality iff observational
    equivalence. Unused joint labels are permitted, so this is an upper bound. -/
theorem finite_joint_code {m n : Nat} (run : H → W → W) (a : W → A) (b : W → B)
    (u : W → Fin m) (v : W → Fin n)
    (hu : ∀ x y, u x = u y ↔ EqRead run a x y)
    (hv : ∀ x y, v x = v y ↔ EqRead run b x y) :
    ∃ c : W → Fin (m*n), ∀ x y,
      c x = c y ↔ EqRead run (fun w => (a w,b w)) x y := by
  refine ⟨fun w => pack (u w) (v w), ?_⟩
  intro x y
  exact (pack_eq _ _ _ _).trans
    ((Iff.intro (fun h => ⟨(hu x y).mp h.1, (hv x y).mp h.2⟩)
      (fun h => ⟨(hu x y).mpr h.1, (hv x y).mpr h.2⟩)).trans (pair_kernel run a b x y).symm)

private def noChange (_ : Unit) (p : Bool × Bool) := p
private def allowSwap (h : Bool) (p : Bool × Bool) :=
  if h then (p.2,p.1) else p

/-- Even retaining the original identity history, enlarging the library can
    separate worlds that both original readout tasks identified. -/
theorem swap_contrast :
    (∀ p, allowSwap false p = noChange () p) ∧
    (EqRead noChange Prod.fst (false,false) (false,true) ∧
     EqRead noChange Prod.fst (false,false) (false,true)) ∧
    ¬ EqRead allowSwap (fun p => (p.1,p.1)) (false,false) (false,true) := by
  refine ⟨fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro h
  have bad : (false, false) = (true, true) := h true
  cases bad

private abbrev Three := Bool × Bool × Bool
private def g (p : Three) : Three := (p.2.1,p.2)
private def h (p : Three) : Three := (p.1,p.2.2,p.2.2)
private def repeatStep (f : Three → Three) : Nat → Three → Three
  | 0, p => p
  | n+1, p => f (repeatStep f n p)
private def mixed : List Bool → Three → Three
  | [], p => p
  | false :: cs, p => mixed cs (g p)
  | true :: cs, p => mixed cs (h p)

private theorem g_first_two {x y : Three} (hf : x.1 = y.1) (hs : x.2.1 = y.2.1)
    (n : Nat) : (repeatStep g n x).1 = (repeatStep g n y).1 ∧
      (repeatStep g n x).2.1 = (repeatStep g n y).2.1 := by
  induction n with
  | zero => exact ⟨hf,hs⟩
  | succ n ih => exact ⟨ih.2,ih.2⟩

private theorem h_first {x y : Three} (hf : x.1 = y.1) (n : Nat) :
    (repeatStep h n x).1 = (repeatStep h n y).1 := by
  induction n with
  | zero => exact hf
  | succ _ ih => exact ih

/-- Each one-letter library permits arbitrary iteration. The composed library
    adds the mixed word h,g, distinguishing a pair invisible under either
    isolated library. This is not a counterexample to pair_kernel. -/
theorem composed_libraries_new_history :
    let x : Three := (false,false,false)
    let y : Three := (false,false,true)
    EqRead (repeatStep g) Prod.fst x y ∧ EqRead (repeatStep h) Prod.fst x y ∧
      ¬ EqRead mixed (fun p => (p.1,p.1)) x y := by
  refine ⟨fun n => (g_first_two (x := (false,false,false)) (y := (false,false,true)) rfl rfl n).1, fun n => h_first (x := (false,false,false)) (y := (false,false,true)) rfl n, ?_⟩
  intro indist
  have bad : (false,false) = (true,true) := indist [true,false]
  cases bad

/-- The controller may reuse the record and its state each round. The entire
    random tape may be included in the initially specified seed. -/
def trajectory (start : R → E → S) (step : Nat → R → E → S → S)
    (r : R) (e : E) : Nat → S
  | 0 => start r e
  | t+1 => step t r e (trajectory start step r e t)

theorem record_trajectory_pointwise (rec : W → R) (start : R → E → S)
    (step : Nat → R → E → S → S) {x y : W} (h : rec x = rec y) (e : E) (t : Nat) :
    trajectory start step (rec x) e t = trajectory start step (rec y) e t := by
  induction t with
  | zero => exact congrArg (fun r => start r e) h
  | succ t ih =>
    change step t (rec x) e _ = step t (rec y) e _
    exact (congrArg (step t (rec x) e) ih).trans
      (congrArg (fun r => step t r e (trajectory start step (rec y) e t)) h)

/-- All trajectory events pull back to THE SAME subset of seeds, not just to
    two equal-probability subsets. -/
theorem trace_event_preimage (rec : W → R) (start : R → E → S)
    (step : Nat → R → E → S → S) {x y : W} (h : rec x = rec y)
    (event : (Nat → S) → Prop) :
    (fun e => event (trajectory start step (rec x) e)) =
    (fun e => event (trajectory start step (rec y) e)) := by
  funext e
  exact congrArg event (funext (record_trajectory_pointwise rec start step h e))

/-- Any common evaluation of seed events (in particular their probability)
    assigns identical values to the inverse images of every trajectory event.
    Neither two independent draws being equal nor a world-conditioned seed law
    that differs between the worlds is assumed. -/
theorem common_seed_pushforward (rec : W → R) (start : R → E → S)
    (step : Nat → R → E → S → S) {x y : W} (h : rec x = rec y)
    (seedLaw : (E → Prop) → V) :
    (fun event : (Nat → S) → Prop => seedLaw (fun e => event (trajectory start step (rec x) e))) =
    (fun event : (Nat → S) → Prop => seedLaw (fun e => event (trajectory start step (rec y) e))) := by
  funext event
  exact congrArg seedLaw (trace_event_preimage rec start step h event)

theorem separating_fact_unavailable (rec : W → R) (start : R → E → S)
    (step : Nat → R → E → S → S) (fact : W → Y)
    {x y : W} (h : rec x = rec y) (hf : fact x ≠ fact y) (e : E) :
    ¬ ∃ answer : (Nat → S) → Y, ∀ w, answer (trajectory start step (rec w) e) = fact w := by
  rintro ⟨answer,hex⟩
  apply hf
  exact (hex x).symm.trans ((congrArg answer
    (funext (record_trajectory_pointwise rec start step h e))).trans (hex y))

private def readSlot (slot : Bool) (p : Bool × Bool) : Bool :=
  if slot then p.2 else p.1
private def agree (p : Bool × Bool) : Bool := p.1 == p.2
private def layout (p : Bool × Bool) : Bool × Bool := (agree p, p.2)

/-- In the original layout, choosing either coordinate and applying any decoder
    cannot decide bit agreement. Reading both does suffice. After a reversible
    change of layout, a single coordinate suffices. Constructing the new layout
    is preprocessing and is NOT declared free. Slot choice precedes its first
    observation; a zero-read decoder is among the constant one-read decoders. -/
theorem one_coordinate_layout :
    (¬ ∃ slot : Bool, ∃ d : Bool → Bool, ∀ p, d (readSlot slot p) = agree p) ∧
    (∀ p, (readSlot false p == readSlot true p) = agree p) ∧
    (∀ p, readSlot false (layout p) = agree p) ∧
    (∀ p, layout (layout p) = p) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · rintro ⟨slot,d,h⟩
    cases slot with
    | false =>
      have x : d false = true := h (false,false)
      have y : d false = false := h (false,true)
      exact Bool.noConfusion (y.symm.trans x)
    | true =>
      have x : d false = true := h (false,false)
      have y : d false = false := h (true,false)
      exact Bool.noConfusion (y.symm.trans x)
  · rintro ⟨u,v⟩
    cases u <;> cases v <;> rfl

/-- Constant records conceal the world bit; a separately supplied seed equal
    to that bit gives a perfect readout. This is a change of premises. -/
theorem correlated_seed_changes_premise :
    let record : Bool → Unit := fun _ => ()
    let start : Unit → Bool → Bool := fun _ e => e
    let step : Nat → Unit → Bool → Bool → Bool := fun _ _ _ s => s
    record false = record true ∧
    (∀ e, trajectory start step (record false) e 0 = trajectory start step (record true) e 0) ∧
    (∀ w, trajectory start step (record w) w 0 = w) := by
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

end GSD29.ReadoutFibers
