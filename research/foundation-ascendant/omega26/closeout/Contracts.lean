import Init

namespace Sharing
variable {I : Type}
def Peak (f : I → Nat) (a : Nat) := (∀ i, f i ≤ a) ∧ ∃ i, f i = a

theorem independent {J : Type} {f : I → Nat} {g : J → Nat} {a b}
    (ha : Peak f a) (hb : Peak g b) :
    Peak (fun p : I × J => f p.1 + g p.2) (a+b) := by
  obtain ⟨hi,i,ei⟩ := ha
  obtain ⟨hj,j,ej⟩ := hb
  exact ⟨fun p => Nat.add_le_add (hi _) (hj _),⟨i,j⟩,by simp only [ei,ej]⟩

theorem sharing {f g : I → Nat} {a b c}
    (ha : Peak f a) (hb : Peak g b) (hc : Peak (fun i => f i + g i) c) :
    max a b ≤ c ∧ c ≤ a+b ∧ (c = a+b ↔ ∃ i, f i = a ∧ g i = b) := by
  obtain ⟨ha,u,hu⟩ := ha
  obtain ⟨hb,v,hv⟩ := hb
  obtain ⟨hc,w,hw⟩ := hc
  have W : f w + g w = c := hw
  have U := ha w
  have V := hb w
  have A : f u + g u ≤ c := hc u
  have B : f v + g v ≤ c := hc v
  refine ⟨by omega,by omega,?_,?_⟩
  · intro e; exact ⟨w,by omega,by omega⟩
  · rintro ⟨i,hi,hj⟩
    have : f i + g i ≤ c := hc i
    omega

theorem margins (M r c a : Nat)  :
    (∃ b d e, a+b=r ∧ a+d=c ∧ a+b+d+e=M) ↔
      r+c-M ≤ a ∧ a ≤ min r c := by
  constructor
  · rintro ⟨b,d,e,h,k,l⟩; omega
  · intro h; exact ⟨r-a,c-a,M+a-r-c,by omega,by omega,by omega⟩

theorem extreme (M r c a : Nat) (hr : r ≤ M) (hc : c ≤ M)
    (lo : r+c-M ≤ a) (hi : a ≤ min r c) :
    r+c-2*min r c = (r-c)+(c-r) ∧
    r+c-2*(r+c-M) = min (r+c) (2*M-r-c) ∧
    (r-c)+(c-r) ≤ r+c-2*a ∧ r+c-2*a ≤ min (r+c) (2*M-r-c) := by omega

theorem growth (a b d : Nat) (f : Nat → Nat) (base : f 0 = a)
    (step : ∀ t, f (t+1) = max a (f t+b+d)) (t : Nat) :
    f t = a + t*(b+d) := by
  induction t with
  | zero => simpa using base
  | succ t ih => rw [step,ih,Nat.succ_mul]; omega

#print axioms independent
#print axioms sharing
#print axioms margins
#print axioms extreme
#print axioms growth
end Sharing

namespace Return
-- w and v have equal gain. A common closing suffix of length k exists.
theorem congruent {a b k D : Nat} (u : D ∣ a+k) (v : D ∣ b+k) :
    a % D = b % D := by
  have h : (a+k+b) % D = b % D := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd u,Nat.zero_add,Nat.mod_mod]
  rw [show a+k+b=b+k+a by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd v,
      Nat.zero_add,Nat.mod_mod] at h
  exact h

variable {G : Type}
theorem factor {m : Nat} (res : G → Nat) (obs : G → Prop)
    (realize : ∀ g, obs g → ∃ n, 0 < n ∧ n % m = res g)
    (d : Nat) (div : d ∣ m) :
    (∀ g, obs g → ∀ n, 0 < n → n % m = res g → d ∣ n) ↔
    (∀ g, obs g → d ∣ res g) := by
  have test (n : Nat) : d ∣ n % m ↔ d ∣ n := by
    have h := Nat.dvd_mul_right_of_dvd div (n/m)
    simpa only [Nat.mod_add_div] using (Nat.dvd_add_iff_left (m:=n%m) h)
  constructor
  · intro h g hg
    obtain ⟨n,hn,e⟩ := realize g hg
    rw [← e]; exact (test n).mpr (h g hg n hn e)
  · intro h g hg n _ e
    apply (test n).mp; rw [e]; exact h g hg
#print axioms congruent
#print axioms factor
end Return

namespace Moments
theorem prior (p : Rat) : (1-2*p)^2 + 4*p*(1-p) = 1 := by grind
theorem covTriple (v a b c : Rat) :
    (v*a*b)*(v*a*c)*(v*b*c) = v^3 * (a*b*c)^2 := by grind
theorem tetrad (v a b c d : Rat) :
    (v*b*d)*(v*a*c) = (v*b*c)*(v*a*d) := by grind
theorem fourth (p a b c d : Rat) :
    let v := p*(1-p)
    let t := v*(1-2*p)
    v*(1-3*v)*a*b*c*d*(v*a*b) =
      (v*a*b)*(v*c*d)*(v*a*b)+(t*a*b*c)*(t*a*b*d) := by
  dsimp
  grind
#print axioms prior
#print axioms covTriple
#print axioms tetrad
#print axioms fourth
end Moments

namespace Testing
-- Two separated families, with the actual law as a competitor.
theorem separate {X : Type} (d : X → X → Rat)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w)
    (D : Rat) (a b observed : X) (gap : D ≤ d a b)
    (near : 2 * d a observed < D) : d a observed < d observed b := by
  have := triangle a observed b
  grind

-- A proposed uniform risk r < 1/2 fails on any sufficiently close pair.
theorem close (r e₁ e₂ tv : Rat) (small : tv < 1-2*r)
    (lower : 1-tv ≤ e₁+e₂) : r < e₁ ∨ r < e₂ := by grind
#print axioms separate
#print axioms close
end Testing
