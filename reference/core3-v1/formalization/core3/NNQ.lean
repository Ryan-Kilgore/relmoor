namespace Core3

/-- Nonnegative rational presentations. Arithmetic does not implicitly reduce. -/
structure NNQ where
  num : Nat
  den : Nat
  pos : 0 < den

namespace NNQ

def zero : NNQ := ⟨0, 1, Nat.zero_lt_succ _⟩
def one : NNQ := ⟨1, 1, Nat.zero_lt_succ _⟩
def Eq (a b : NNQ) : Prop := a.num * b.den = b.num * a.den
def Le (a b : NNQ) : Prop := a.num * b.den ≤ b.num * a.den
def Lt (a b : NNQ) : Prop := a.num * b.den < b.num * a.den
instance : LE NNQ := ⟨Le⟩
instance : LT NNQ := ⟨Lt⟩
instance (a b : NNQ) : Decidable (Eq a b) := inferInstanceAs (Decidable (_ = _ : Prop))
instance (a b : NNQ) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : NNQ) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

def add (a b : NNQ) : NNQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩
def mul (a b : NNQ) : NNQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩
def div (a b : NNQ) (positive : 0 < b.num) : NNQ := mul a ⟨b.den, b.num, positive⟩
def min (a b : NNQ) : NNQ := if a ≤ b then a else b

def reduce (a : NNQ) : NNQ :=
  let g := a.num.gcd a.den
  ⟨a.num / g, a.den / g,
    Nat.div_pos (Nat.le_of_dvd a.pos (Nat.gcd_dvd_right ..)) (Nat.gcd_pos_of_pos_right _ a.pos)⟩

theorem reduce_eq (a : NNQ) : Eq a.reduce a := by
  let g := a.num.gcd a.den
  change a.num / g * a.den = a.num * (a.den / g)
  calc
    _ = a.num / g * (a.den / g * g) :=
      congrArg (a.num / g * ·) (Nat.div_mul_cancel (Nat.gcd_dvd_right a.num a.den)).symm
    _ = (a.num / g * g) * (a.den / g) := by ac_rfl
    _ = _ := congrArg (· * (a.den / g)) (Nat.div_mul_cancel (Nat.gcd_dvd_left a.num a.den))

theorem eq_refl (a : NNQ) : Eq a a := rfl
theorem eq_symm {a b : NNQ} (h : Eq a b) : Eq b a := h.symm
theorem le_refl (a : NNQ) : a ≤ a := Nat.le_refl _
theorem le_total (a b : NNQ) : a ≤ b ∨ b ≤ a := Nat.le_total ..
theorem le_of_eq {a b : NNQ} (h : Eq a b) : a ≤ b := Nat.le_of_eq h
theorem eq_of_le_of_le {a b : NNQ} (h : a ≤ b) (g : b ≤ a) : Eq a b := Nat.le_antisymm h g

theorem le_trans {a b c : NNQ} (h : a ≤ b) (g : b ≤ c) : a ≤ c := by
  change a.num * c.den ≤ c.num * a.den
  apply Nat.le_of_mul_le_mul_right (c := b.den) _ b.pos
  calc
    _ = (a.num * b.den) * c.den := by ac_rfl
    _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right _ h
    _ = (b.num * c.den) * a.den := by ac_rfl
    _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right _ g
    _ = _ := by ac_rfl

theorem eq_trans {a b c : NNQ} (h : Eq a b) (g : Eq b c) : Eq a c :=
  eq_of_le_of_le (le_trans (le_of_eq h) (le_of_eq g))
    (le_trans (le_of_eq (eq_symm g)) (le_of_eq (eq_symm h)))

instance : Setoid NNQ := ⟨Eq, eq_refl, eq_symm, eq_trans⟩
instance : Trans Eq Eq Eq := ⟨eq_trans⟩
instance : Trans Le Le Le := ⟨le_trans⟩

theorem not_le_iff_lt {a b : NNQ} : ¬ b ≤ a ↔ a < b :=
  ⟨Nat.lt_of_not_ge, Nat.not_le_of_gt⟩

theorem lt_of_lt_of_le {a b c : NNQ} (h : a < b) (g : b ≤ c) : a < c :=
  not_le_iff_lt.mp fun hc => (not_le_iff_lt.mpr h) (le_trans g hc)

theorem lt_of_le_of_lt {a b c : NNQ} (h : a ≤ b) (g : b < c) : a < c :=
  not_le_iff_lt.mp fun hc => (not_le_iff_lt.mpr g) (le_trans hc h)

theorem lt_trans {a b c : NNQ} (h : a < b) (g : b < c) : a < c :=
  lt_of_lt_of_le h (Nat.le_of_lt g)

theorem zero_le (a : NNQ) : zero ≤ a := by
  change 0 * a.den ≤ a.num * 1
  rw [Nat.zero_mul]
  exact Nat.zero_le _
theorem pos_iff (a : NNQ) : zero < a ↔ 0 < a.num := by
  change 0 * a.den < a.num * 1 ↔ _
  simp only [Nat.zero_mul, Nat.mul_one]

theorem eq_zero_iff (a : NNQ) : Eq a zero ↔ a.num = 0 := by
  change a.num * 1 = 0 * a.den ↔ _
  simp only [Nat.zero_mul, Nat.mul_one]

theorem zero_ne_one : ¬ Eq zero one := by decide

theorem add_comm (a b : NNQ) : Eq (add a b) (add b a) := by
  unfold Eq add
  dsimp only
  ac_rfl

theorem add_assoc (a b c : NNQ) : Eq (add (add a b) c) (add a (add b c)) := by
  unfold Eq add
  dsimp only
  simp only [Nat.add_mul]
  ac_rfl

theorem add_zero (a : NNQ) : Eq (add a zero) a := by
  unfold Eq add zero
  simp only [Nat.mul_one, Nat.zero_mul, Nat.add_zero]

theorem zero_add (a : NNQ) : Eq (add zero a) a := eq_trans (add_comm ..) (add_zero _)

theorem mul_comm (a b : NNQ) : Eq (mul a b) (mul b a) := by
  unfold Eq mul
  dsimp only
  ac_rfl

theorem mul_assoc (a b c : NNQ) : Eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold Eq mul
  dsimp only
  ac_rfl

theorem mul_one (a : NNQ) : Eq (mul a one) a := by
  unfold Eq mul one
  simp only [Nat.mul_one]

theorem one_mul (a : NNQ) : Eq (mul one a) a := eq_trans (mul_comm ..) (mul_one _)

theorem mul_zero (a : NNQ) : Eq (mul a zero) zero := eq_zero_iff _ |>.mpr (Nat.mul_zero _)
theorem zero_mul (a : NNQ) : Eq (mul zero a) zero := eq_trans (mul_comm ..) (mul_zero _)

theorem mul_add (a b c : NNQ) : Eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold Eq add mul
  dsimp only
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem add_le_add_right_iff {a b : NNQ} (c : NNQ) : add a c ≤ add b c ↔ a ≤ b := by
  change (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
    (b.num * c.den + c.num * b.den) * (a.den * c.den) ↔ _
  simp only [Nat.add_mul]
  -- Factor the two cross products against the same positive denominator.
  have l : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by ac_rfl
  have r : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by ac_rfl
  have same : c.num * b.den * (a.den * c.den) = c.num * a.den * (b.den * c.den) := by ac_rfl
  rw [l, r, same]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right h) (Nat.mul_pos c.pos c.pos),
    fun h => Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _⟩

theorem add_le_add {a b c d : NNQ} (h : a ≤ b) (g : c ≤ d) : add a c ≤ add b d :=
  le_trans ((add_le_add_right_iff c).mpr h)
    (le_trans (le_of_eq (add_comm b c)) (le_trans ((add_le_add_right_iff b).mpr g) (le_of_eq (add_comm d b))))

theorem add_congr {a b c d : NNQ} (h : Eq a b) (g : Eq c d) : Eq (add a c) (add b d) :=
  eq_of_le_of_le (add_le_add (le_of_eq h) (le_of_eq g))
    (add_le_add (le_of_eq (eq_symm h)) (le_of_eq (eq_symm g)))

theorem add_lt_add_right {a b : NNQ} (h : a < b) (c : NNQ) : add a c < add b c :=
  not_le_iff_lt.mp (fun h' => (not_le_iff_lt.mpr h) ((add_le_add_right_iff c).mp h'))

theorem add_lt_add_left {a b : NNQ} (h : a < b) (c : NNQ) : add c a < add c b :=
  lt_of_le_of_lt (le_of_eq (add_comm c a)) (lt_of_lt_of_le (add_lt_add_right h c) (le_of_eq (add_comm b c)))

theorem mul_le_mul_left {a b : NNQ} (h : a ≤ b) (c : NNQ) : mul c a ≤ mul c b := by
  change (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  calc
    _ = (a.num * b.den) * (c.num * c.den) := by ac_rfl
    _ ≤ (b.num * a.den) * (c.num * c.den) := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem mul_le_mul_left_iff {a b : NNQ} {c : NNQ} (hc : 0 < c.num) : mul c a ≤ mul c b ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => mul_le_mul_left h c⟩
  change a.num * b.den ≤ b.num * a.den
  apply Nat.le_of_mul_le_mul_right (c := c.num * c.den) _ (Nat.mul_pos hc c.pos)
  calc
    _ = (c.num * a.num) * (c.den * b.den) := by ac_rfl
    _ ≤ (c.num * b.num) * (c.den * a.den) := h
    _ = _ := by ac_rfl

theorem mul_lt_mul_left {a b c : NNQ} (h : a < b) (hc : 0 < c.num) : mul c a < mul c b :=
  not_le_iff_lt.mp (fun h' => (not_le_iff_lt.mpr h) ((mul_le_mul_left_iff hc).mp h'))

theorem mul_congr {a b c d : NNQ} (h : Eq a b) (g : Eq c d) : Eq (mul a c) (mul b d) := by
  change (a.num * c.num) * (b.den * d.den) = (b.num * d.num) * (a.den * c.den)
  calc
    _ = (a.num * b.den) * (c.num * d.den) := by ac_rfl
    _ = (b.num * a.den) * (d.num * c.den) := by rw [h, g]
    _ = _ := by ac_rfl

theorem mul_pos_iff (a b : NNQ) : 0 < (mul a b).num ↔ 0 < a.num ∧ 0 < b.num := by
  change 0 < a.num * b.num ↔ _
  constructor
  · intro h
    cases ha : a.num <;> cases hb : b.num <;> simp_all only [Nat.zero_mul, Nat.mul_zero,
      Nat.lt_irrefl, Nat.zero_lt_succ, and_self]
  · exact fun ⟨h, g⟩ => Nat.mul_pos h g

theorem add_pos_iff (a b : NNQ) : 0 < (add a b).num ↔ 0 < a.num ∨ 0 < b.num := by
  change 0 < a.num * b.den + b.num * a.den ↔ _
  cases ha : a.num with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.lt_irrefl, false_or]
    constructor
    · intro h
      cases hb : b.num with
      | zero => simp only [hb, Nat.zero_mul, Nat.lt_irrefl] at h
      | succ _ => exact Nat.zero_lt_succ _
    · exact fun h => Nat.mul_pos h a.pos
  | succ _ =>
    simp only [Nat.zero_lt_succ, true_or, iff_true]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ _) b.pos) (Nat.le_add_right ..)

theorem div_self (a : NNQ) (h : 0 < a.num) : Eq (div a a h) one := by
  unfold div Eq mul one
  dsimp only
  simp only [Nat.mul_one, Nat.mul_comm]

theorem min_le_left (a b : NNQ) : min a b ≤ a := by
  unfold min
  split
  · exact le_refl _
  · rename_i h
    exact (le_total a b).resolve_left h

theorem min_le_right (a b : NNQ) : min a b ≤ b := by
  unfold min
  split
  · assumption
  · exact le_refl _

theorem le_min {a b c : NNQ} (h : a ≤ b) (g : a ≤ c) : a ≤ min b c := by
  unfold min
  split <;> assumption

theorem lt_min_iff {a b c : NNQ} : a < min b c ↔ a < b ∧ a < c := by
  refine ⟨fun h => ⟨lt_of_lt_of_le h (min_le_left ..), lt_of_lt_of_le h (min_le_right ..)⟩, ?_⟩
  intro ⟨h, g⟩
  unfold min
  split <;> assumption

end NNQ
end Core3
