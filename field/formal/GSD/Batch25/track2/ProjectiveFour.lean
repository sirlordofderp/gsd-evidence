import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GSD25.ProjectiveFour
noncomputable section

/-- Four stored coordinates, and the six independent entries of a real
symmetric three-by-three matrix. -/
structure Code where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

structure Sym where
  p11 : ℝ
  p22 : ℝ
  p33 : ℝ
  p12 : ℝ
  p13 : ℝ
  p23 : ℝ

def encode (x y z : ℝ) : Code :=
  ⟨x^2-y^2, 2*x*y, x*z, y*z⟩

noncomputable def radius (s : Code) : ℝ :=
  Real.sqrt (s.a^2+s.b^2)

noncomputable def decode (s : Code) : Sym :=
  ⟨(radius s + s.a)/2, (radius s - s.a)/2, 1-radius s, s.b/2, s.c, s.d⟩

def projector (x y z : ℝ) : Sym :=
  ⟨x^2, y^2, z^2, x*y, x*z, y*z⟩

/-- Precise algebraic reconstruction: no branch or nonzero-coordinate premise. -/
theorem decode_encode (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    decode (encode x y z) = projector x y z := by
  have hr : radius (encode x y z) = x^2+y^2 := by
    change Real.sqrt ((x^2-y^2)^2 + (2*x*y)^2) = x^2+y^2
    rw [show (x^2-y^2)^2 + (2*x*y)^2 = (x^2+y^2)^2 by ring,
      Real.sqrt_sq (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  rw [decode, hr]
  simp only [encode, projector, Sym.mk.injEq]
  exact ⟨by ring, by ring, by linarith only [h], by ring, trivial, trivial⟩

/-- The four numbers are invariant under reversing the orientation. -/
theorem encode_antipodal (x y z : ℝ) :
    encode (-x) (-y) (-z) = encode x y z := by
  simp only [encode, Code.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

private theorem outer_fiber {I : Type} (x y : I → ℝ) (hx : ∃ i, x i ≠ 0)
    (h : ∀ i j, x i * x j = y i * y j) :
    (∀ i, y i = x i) ∨ (∀ i, y i = -x i) := by
  rcases hx with ⟨k,hk⟩
  have hkprod : (x k - y k) * (x k + y k) = 0 := by
    nlinarith only [h k k]
  rcases mul_eq_zero.mp hkprod with he|he
  · have hyk : y k = x k := (sub_eq_zero.mp he).symm
    left
    intro i
    have hc : (y i-x i) * x k = 0 := by
      have hz := h i k
      rw [hyk] at hz
      nlinarith only [hz]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hk)
  · have hyk : y k = -x k := by linarith only [he]
    right
    intro i
    have hc : (y i+x i) * x k = 0 := by
      have hz := h i k
      rw [hyk] at hz
      nlinarith only [hz]
    linarith only [(mul_eq_zero.mp hc).resolve_right hk]

private inductive Axis where | x | y | z
private def atAxis (x y z : ℝ) : Axis → ℝ | .x => x | .y => y | .z => z

/-- Equality of legal four-codes is precisely equality up to global sign.
The proof uses all necessary projector entries, including off-diagonals. -/
theorem unit_code_fibers (x y z u v w : ℝ)
    (h1 : x^2+y^2+z^2=1) (h2 : u^2+v^2+w^2=1) :
    encode x y z = encode u v w ↔
      (u=x ∧ v=y ∧ w=z) ∨ (u= -x ∧ v= -y ∧ w= -z) := by
  constructor
  · intro he
    have hd := congrArg decode he
    rw [decode_encode x y z h1, decode_encode u v w h2] at hd
    have hentries : x^2=u^2 ∧ y^2=v^2 ∧ z^2=w^2 ∧ x*y=u*v ∧ x*z=u*w ∧ y*z=v*w := by
      simpa only [projector, Sym.mk.injEq] using hd
    rcases hentries with ⟨h11,h22,h33,h12,h13,h23⟩
    have hall (i j : Axis) :
        atAxis x y z i * atAxis x y z j = atAxis u v w i * atAxis u v w j := by
      cases i <;> cases j <;> simp only [atAxis] <;>
        first | exact h12 | exact h13 | exact h23 |
          nlinarith only [h11] | nlinarith only [h22] | nlinarith only [h33] |
          nlinarith only [h12] | nlinarith only [h13] | nlinarith only [h23]
    have hx : ∃ i, atAxis x y z i ≠ 0 := by
      by_contra! h
      have ha := h Axis.x; have hb := h Axis.y; have hc := h Axis.z
      change x=0 at ha; change y=0 at hb; change z=0 at hc
      rw [ha,hb,hc] at h1
      norm_num at h1
    rcases outer_fiber (atAxis x y z) (atAxis u v w) hx hall with h | h
    · exact Or.inl ⟨h .x, h .y, h .z⟩
    · exact Or.inr ⟨h .x, h .y, h .z⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · rfl
    · exact (encode_antipodal x y z).symm

def quad (p : Sym) (u v w : ℝ) : ℝ :=
  p.p11*u^2+p.p22*v^2+p.p33*w^2+2*p.p12*u*v+2*p.p13*u*w+2*p.p23*v*w

/-- Every directional squared readout follows from the decoded projector. -/
theorem unit_queries (x y z u v w : ℝ) (h : x^2+y^2+z^2=1) :
    quad (decode (encode x y z)) u v w = (u*x+v*y+w*z)^2 := by
  rw [decode_encode x y z h]
  unfold quad projector
  ring

def codeDiffSq (s t : Code) : ℝ :=
  (s.a-t.a)^2+(s.b-t.b)^2+(s.c-t.c)^2+(s.d-t.d)^2

def frobDiffSq (p q : Sym) : ℝ :=
  (p.p11-q.p11)^2+(p.p22-q.p22)^2+(p.p33-q.p33)^2+
    2*((p.p12-q.p12)^2+(p.p13-q.p13)^2+(p.p23-q.p23)^2)

theorem exact_decoder_error (s t : Code) :
    frobDiffSq (decode s) (decode t) =
      3/2 * (radius s-radius t)^2 + ((s.a-t.a)^2+(s.b-t.b)^2)/2 +
      2*(s.c-t.c)^2+2*(s.d-t.d)^2 := by
  unfold frobDiffSq decode
  ring

private theorem radius_sq (s : Code) : radius s^2 = s.a^2+s.b^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Two-dimensional Cauchy-Schwarz, by the exact square identity for the
dot product and the alternating product. -/
theorem radius_diff_bound (s t : Code) :
    (radius s-radius t)^2 ≤ (s.a-t.a)^2+(s.b-t.b)^2 := by
  have hp : 0 ≤ radius s * radius t :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (s.a*t.a+s.b*t.b)^2+(s.a*t.b-s.b*t.a)^2 =
      (radius s*radius t)^2 := by
    rw [mul_pow, radius_sq, radius_sq]
    ring
  have hb : (s.a*t.a+s.b*t.b)^2 ≤ (radius s*radius t)^2 := by
    linarith only [he, sq_nonneg (s.a*t.b-s.b*t.a)]
  have hc : s.a*t.a+s.b*t.b ≤ radius s*radius t :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hb hp)
  nlinarith only [hc, radius_sq s, radius_sq t]

/-- Squared, exact Frobenius stability on arbitrary real codes, including
off-image codes. This is the square of the stated √2-Lipschitz estimate. -/
theorem decoder_error_bound (s t : Code) :
    frobDiffSq (decode s) (decode t) ≤ 2 * codeDiffSq s t := by
  rw [exact_decoder_error]
  unfold codeDiffSq
  linarith only [radius_diff_bound s t]

end

end GSD25.ProjectiveFour
