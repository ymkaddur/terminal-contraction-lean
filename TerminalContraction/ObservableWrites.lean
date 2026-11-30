import Init

/-! Pure state transitions with optional, terminal observations.
An element of a schedule carries a visibility flag and an input. -/
namespace ObservableWrites

variable {S I O : Type}

def dense (write : S → I → S) (read : S → I → O) :
    S → List (Bool × I) → S × List (Bool × O)
  | s, [] => (s, [])
  | s, (b,x) :: xs =>
      let r := dense write read (write s x) xs
      (r.1, (b,read s x) :: r.2)

def visible : List (Bool × O) → List O
  | [] => []
  | (true,y) :: ys => y :: visible ys
  | (false,_) :: ys => visible ys

def selective (write : S → I → S) (read : S → I → O) :
    S → List (Bool × I) → S × List O
  | s, [] => (s, [])
  | s, (b,x) :: xs =>
      let r := selective write read (write s x) xs
      if b then (r.1, read s x :: r.2) else r

theorem selective_correct (w : S → I → S) (r : S → I → O)
    (s : S) (xs : List (Bool × I)) :
    selective w r s xs = ((dense w r s xs).1, visible (dense w r s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,x⟩
    cases b <;> simp [selective, dense, visible, ih]

def trace (w : S → I → S) (r : S → I → O) : S → List I → List O
  | _, [] => []
  | s, x :: xs => r s x :: trace w r (w s x) xs

def FutureEq (w : S → I → S) (r : S → I → O) (s t : S) : Prop :=
  ∀ xs, trace w r s xs = trace w r t xs

/-- One-step characterization also applies when physical successor states differ. -/
theorem future_iff (w : S → I → S) (r : S → I → O) (s t : S) :
    FutureEq w r s t ↔ ∀ x, r s x = r t x ∧ FutureEq w r (w s x) (w t x) := by
  constructor
  · intro h x
    constructor
    · exact (List.cons.inj (h [x])).1
    · intro xs
      exact (List.cons.inj (h (x :: xs))).2
  · intro h xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hstep := h x
      simp only [trace, hstep.1, hstep.2 xs]

theorem all_continuations (w : S → I → S) (r : S → I → O) (s : S)
    (xs : List (Bool × I)) :
    FutureEq w r (selective w r s xs).1 (dense w r s xs).1 := by
  rw [selective_correct]
  intro ys
  rfl

def fullCost (w : S → I → S) (base observer : S → I → Nat) :
    S → List (Bool × I) → Nat
  | _, [] => 0
  | s, (_,x) :: xs => base s x + observer s x + fullCost w base observer (w s x) xs

def cutCost (w : S → I → S) (base observer : S → I → Nat) :
    S → List (Bool × I) → Nat
  | _, [] => 0
  | s, (b,x) :: xs =>
    (base s x + if b then observer s x else 0) + cutCost w base observer (w s x) xs

def credit (w : S → I → S) (observer : S → I → Nat) :
    S → List (Bool × I) → Nat
  | _, [] => 0
  | s, (b,x) :: xs => (if b then 0 else observer s x) + credit w observer (w s x) xs

theorem price_identity (w : S → I → S) (base observer : S → I → Nat)
    (s : S) (xs : List (Bool × I)) :
    fullCost w base observer s xs = cutCost w base observer s xs + credit w observer s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨b,x⟩
    cases b <;> simp only [fullCost, cutCost, credit, Bool.false_eq_true, if_false, if_true,
      Nat.add_zero, Nat.zero_add, ih] <;> omega

/-- Equal immediate readings can conceal a cut that destroys a future observation. -/
theorem lost_write_witness :
    let w := fun (s : Nat) (x : Bool) => if x then s + 1 else s
    let r := fun (s : Nat) (x : Bool) => if x then 0 else s
    r 0 true = r 1 true ∧ ¬ FutureEq w r 0 1 := by
  dsimp [FutureEq]
  constructor
  · rfl
  · intro h
    have bad := h [false]
    simp [trace] at bad

end ObservableWrites
