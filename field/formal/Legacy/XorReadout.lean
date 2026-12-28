import Lean

namespace UCFH.Xor
universe u
variable {X : Type u}

def syndrome (rows : List (X → Bool)) (x : X) : List Bool :=
  rows.map (fun f => f x)

def evaluate : List Bool → List Bool → Bool
  | a :: as, b :: bs => Bool.xor (a && b) (evaluate as bs)
  | _, _ => false

-- Intrinsic direct expression on the record, independently of the decoder.
def expression (x : X) : List Bool → List (X → Bool) → Bool
  | a :: as, f :: fs => Bool.xor (a && f x) (expression x as fs)
  | _, _ => false

theorem decoder_correct (rows : List (X → Bool)) (weights : List Bool) (x : X) :
    evaluate weights (syndrome rows x) = expression x weights rows := by
  induction rows generalizing weights with
  | nil => cases weights <;> rfl
  | cons f fs ih =>
    cases weights with
    | nil => rfl
    | cons w ws =>
      change Bool.xor (w && f x) (evaluate ws (syndrome fs x)) =
        Bool.xor (w && f x) (expression x ws fs)
      rw [ih ws]

def decode (phase : Bool) (weights bits : List Bool) : Bool :=
  Bool.xor phase (evaluate weights bits)

theorem phase_decoder_correct (rows : List (X → Bool)) (weights : List Bool)
    (phase : Bool) (x : X) :
    decode phase weights (syndrome rows x) =
      Bool.xor phase (expression x weights rows) := by
  unfold decode
  rw [decoder_correct rows weights x]

theorem equal_syndrome_equal_output (rows : List (X → Bool))
    (weights : List Bool) (phase : Bool) {x y : X}
    (h : syndrome rows x = syndrome rows y) :
    Bool.xor phase (expression x weights rows) =
      Bool.xor phase (expression y weights rows) := by
  calc
    _ = decode phase weights (syndrome rows x) :=
      (phase_decoder_correct rows weights phase x).symm
    _ = decode phase weights (syndrome rows y) :=
      congrArg (decode phase weights) h
    _ = _ := phase_decoder_correct rows weights phase y

theorem syndrome_append (rows extra : List (X → Bool)) (x : X) :
    syndrome (rows ++ extra) x = syndrome rows x ++ syndrome extra x := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    change f x :: syndrome (fs ++ extra) x =
      f x :: (syndrome fs x ++ syndrome extra x)
    rw [ih]

def takePrefix : Nat → List Bool → List Bool
  | 0, _ => []
  | Nat.succ _, [] => []
  | Nat.succ n, b :: bs => b :: takePrefix n bs

theorem old_values_recoverable (rows extra : List (X → Bool)) (x : X) :
    takePrefix rows.length (syndrome (rows ++ extra) x) = syndrome rows x := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    change f x :: takePrefix fs.length (syndrome (fs ++ extra) x) =
      f x :: syndrome fs x
    rw [ih]

theorem append_no_loss (rows extra : List (X → Bool)) {x y : X}
    (h : syndrome (rows ++ extra) x = syndrome (rows ++ extra) y) :
    syndrome rows x = syndrome rows y := by
  have hh := congrArg (takePrefix rows.length) h
  rw [old_values_recoverable rows extra x, old_values_recoverable rows extra y] at hh
  exact hh

def visible : List (Bool × Bool → Bool) := [Prod.fst]

theorem hidden_no_decoder :
    ¬ (∃ d : List Bool → Bool, ∀ x : Bool × Bool, d (syndrome visible x) = x.2) := by
  intro h
  obtain ⟨d, hd⟩ := h
  have a : d [false] = false := hd (false, false)
  have b : d [false] = true := hd (false, true)
  have eq : false = true := a.symm.trans b
  cases eq

theorem hidden_with_patch (x : Bool × Bool) :
    decode false [false, true] (syndrome (visible ++ [Prod.snd]) x) = x.2 := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

#print axioms decoder_correct
#print axioms phase_decoder_correct
#print axioms equal_syndrome_equal_output
#print axioms syndrome_append
#print axioms old_values_recoverable
#print axioms append_no_loss
#print axioms hidden_no_decoder
#print axioms hidden_with_patch

end UCFH.Xor
