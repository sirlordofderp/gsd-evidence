import Lean

namespace CSC27.EdgeTokens

abbrev Word := List Bool

/-- The literal binary spelling specified for an edge i --b--> j. -/
def code (m i : Nat) (b : Bool) (j : Nat) : Word :=
  List.replicate (m+1-i) false ++ ([true,b,true] ++ List.replicate j false)

private def takePad : Word → Nat × Word
  | [] => (0, [])
  | true :: w => (0, true :: w)
  | false :: w => let (n,v) := takePad w; (n+1,v)

private theorem takePad_spec (n : Nat) (w : Word) :
    takePad (List.replicate n false ++ (true :: w)) = (n, true :: w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, takePad, ih]

/-- Decode an edge spelling. Arbitrary unlicensed bit strings need not be rejected. -/
def readEdge (m : Nat) (w : Word) : Option (Nat × Bool × Nat) :=
  match takePad w with
  | (n, true :: b :: true :: tail) => some (m+1-n,b,tail.length)
  | _ => none

theorem decode_literal {m i j : Nat} (hi : i ≤ m) (b : Bool) :
    readEdge m (code m i b j) = some (i,b,j) := by
  have h : m + 1 - (m + 1 - i) = i := by omega
  simp [readEdge, code, takePad_spec, List.length_replicate, h]

theorem different_edges_have_different_spellings {m i j k l : Nat} {b c : Bool}
    (hi : i ≤ m) (hk : k ≤ m) :
    code m i b j = code m k c l ↔ i = k ∧ b = c ∧ j = l := by
  constructor
  · intro h
    have de := congrArg (readEdge m) h
    simpa [decode_literal hi, decode_literal hk] using de
  · rintro ⟨rfl,rfl,rfl⟩; rfl

def ones : Word → Nat
  | [] => 0
  | false :: w => ones w
  | true :: w => ones w + 1

private theorem ones_append (v w : Word) : ones (v ++ w) = ones v + ones w := by
  induction v with
  | nil => simp [ones]
  | cons b v ih => cases b <;> simp [ones, ih] <;> omega

private theorem ones_zeros (n : Nat) : ones (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate, ones] using ih

/-- A raw token has two or three ones, regardless of its zero padding. -/
theorem marker_weight (m i : Nat) (b : Bool) (j : Nat) :
    2 ≤ ones (code m i b j) ∧ ones (code m i b j) ≤ 3 := by
  cases b <;> simp [code, ones_append, ones_zeros, ones]

/-- A subset of the permitted edges; this includes the archived finite graph. -/
def Token (m : Nat) (E : Nat → Bool → Nat → Prop) (w : Word) : Prop :=
  ∃ i b j, i ≤ m ∧ j ≤ m ∧ E i b j ∧ w = code m i b j

inductive Generated (D : Word → Prop) : Word → Prop
  | nil : Generated D []
  | cons {x y : Word} : D x → Generated D y → Generated D (x ++ y)

def Atom (D : Word → Prop) (w : Word) : Prop :=
  Generated D w ∧ w ≠ [] ∧
    ¬ ∃ x y, x ≠ [] ∧ y ≠ [] ∧ Generated D x ∧ Generated D y ∧ w = x ++ y

private theorem token_weight {m E w} (h : Token m E w) : 2 ≤ ones w ∧ ones w ≤ 3 := by
  rcases h with ⟨i,b,j,_,_,_,rfl⟩; exact marker_weight m i b j

private theorem generated_weight {m E w} (h : Generated (Token m E) w) (pos : w ≠ []) :
    2 ≤ ones w := by
  cases h with
  | nil => exact (pos rfl).elim
  | @cons x y hx _ => rw [ones_append]; exact Nat.le_trans (token_weight hx).1 (Nat.le_add_right _ _)

/-- Each listed edge is a necessary literal generator, and every irreducible
    of the entire raw generated language is one of those listed edges. -/
theorem atoms_exactly_edge_tokens (m : Nat) (E : Nat → Bool → Nat → Prop) (w : Word) :
    Atom (Token m E) w ↔ Token m E w := by
  constructor
  · rintro ⟨gen, pos, indiv⟩
    cases gen with
    | nil => exact (pos rfl).elim
    | @cons x y hx gy =>
      by_cases e : y = []
      · simpa [e] using hx
      · have nx : x ≠ [] := by
          intro z; have k := (token_weight hx).1; simp [z, ones] at k
        have gx : Generated (Token m E) x := by
          simpa using (Generated.cons hx Generated.nil)
        exact (indiv ⟨x,y,nx,e,gx,gy,rfl⟩).elim
  · intro hw
    have weight := token_weight hw
    refine ⟨?_, ?_, ?_⟩
    · simpa using (Generated.cons hw Generated.nil)
    · intro e; simp [e, ones] at weight
    · rintro ⟨x,y,nx,ny,gx,gy,rfl⟩
      have a := generated_weight gx nx
      have b := generated_weight gy ny
      rw [ones_append] at weight
      omega

/-- List the two labeled advancing edges from each of the first k
    positive indices. The separate edge 0 --1--> 1 is added below. -/
private def advancing (m : Nat) : Nat → List Word
  | 0 => []
  | k+1 => code m (k+1) false (k+2) :: code m (k+1) true (k+2) :: advancing m k

/-- n is m-1 in the archived graph. Two loops at zero, one initial forward
    edge, and both labels on each later forward edge are explicitly listed. -/
def listing (n : Nat) : List Word :=
  let m := n+1
  code m 0 false 0 :: code m 0 true 0 :: code m 0 true 1 :: advancing m n

def literalSymbols : List Word → Nat
  | [] => 0
  | w :: rest => w.length + literalSymbols rest

private theorem advancing_size (m k : Nat) (limit : k ≤ m) :
    (advancing m k).length = 2*k ∧ literalSymbols (advancing m k) = (2*k)*(m+5) := by
  induction k with
  | zero => simp [advancing, literalSymbols]
  | succ k ih =>
    have prior := ih (by omega)
    have lens (b : Bool) : (code m (k+1) b (k+2)).length = m+5 := by
      simp [code, List.length_replicate]; omega
    simp [advancing,literalSymbols,lens,prior.1,prior.2,Nat.mul_succ,Nat.add_mul]
    omega

/-- Exact cost of explicitly listing the archived graph's edge spellings.
    The second identity states the two-symbol saving from the two loop edges. -/
theorem concrete_listing_size (n : Nat) :
    (listing n).length = 2*(n+1)+1 ∧
    literalSymbols (listing n) + 2 = (2*(n+1)+1)*((n+1)+5) := by
  have prior := advancing_size (n+1) n (by omega)
  have loops (b : Bool) : (code (n+1) 0 b 0).length = (n+1)+4 := by
    simp [code, List.length_replicate]
  have start : (code (n+1) 0 true 1).length = (n+1)+5 := by
    simp [code, List.length_replicate]
  simp [listing, literalSymbols, loops, start, prior.1, prior.2, Nat.mul_succ, Nat.add_mul]
  omega

end CSC27.EdgeTokens
