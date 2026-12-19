import NNQ

namespace Core3
local notation "QEq" => NNQ.Eq
local infix:50 " ≈ₙ " => NNQ.Eq

/-- Sum over atom occurrences, without coalescing equal outcomes. -/
def wsum : List (X × NNQ) → (X → NNQ) → NNQ
  | [], _ => NNQ.zero
  | (x,w) :: xs, f => (w.mul (f x)).add (wsum xs f)

namespace Dist

def scaleAtoms (w : NNQ) (xs : List (X × NNQ)) : List (X × NNQ) :=
  xs.map fun (x,v) => (x,w.mul v)

def bindAtoms (xs : List (X × NNQ)) (g : X → List (Y × NNQ)) : List (Y × NNQ) :=
  xs.flatMap fun (x,w) => scaleAtoms w (g x)

def positive (xs : List (X × NNQ)) : List X :=
  xs.filterMap fun (x,w) => if 0 < w.num then some x else none

theorem mem_positive {xs : List (X × NNQ)} {x : X} :
    x ∈ positive xs ↔ ∃ w, (x,w) ∈ xs ∧ 0 < w.num := by
  rw [positive, List.mem_filterMap]
  constructor
  · rintro ⟨⟨y,w⟩,hm,hy⟩
    by_cases hp : 0 < w.num
    · have h : y = x := by simpa [hp] using hy
      exact ⟨w,h ▸ hm,hp⟩
    · simp [hp] at hy
  · rintro ⟨w,hm,hp⟩
    exact ⟨(x,w),hm,by simp [hp]⟩

theorem mem_positive_map {xs : List (X × NNQ)} {g : X → Y} {y : Y} :
    y ∈ positive (xs.map fun (x,w) => (g x,w)) ↔ ∃ x ∈ positive xs, g x = y := by
  simp only [mem_positive, List.mem_map]
  constructor
  · rintro ⟨w,⟨⟨x,v⟩,hm,h⟩,hp⟩
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact ⟨x,⟨v,hm,hp⟩,he⟩
  · rintro ⟨x,⟨w,hm,hp⟩,rfl⟩
    exact ⟨w,⟨(x,w),hm,rfl⟩,hp⟩

theorem mem_positive_bind {xs : List (X × NNQ)} {g : X → List (Y × NNQ)} {y : Y} :
    y ∈ positive (bindAtoms xs g) ↔ ∃ x ∈ positive xs, y ∈ positive (g x) := by
  simp only [mem_positive, bindAtoms, List.mem_flatMap]
  constructor
  · rintro ⟨z,⟨⟨x,w⟩,hx,hy⟩,hp⟩
    obtain ⟨⟨u,v⟩,hu,h⟩ := List.mem_map.mp hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨hw,hv⟩ := (NNQ.mul_pos_iff w v).mp hp
    exact ⟨x,⟨w,hx,hw⟩,⟨v,hu,hv⟩⟩
  · rintro ⟨x,⟨w,hx,hw⟩,⟨v,hy,hv⟩⟩
    exact ⟨w.mul v,⟨(x,w),hx,List.mem_map.mpr ⟨(y,v),hy,rfl⟩⟩,
      (NNQ.mul_pos_iff w v).mpr ⟨hw,hv⟩⟩

theorem positive_cons (x : X) (w : NNQ) (xs : List (X × NNQ)) (y : X) :
    y ∈ positive ((x,w)::xs) ↔ (y = x ∧ 0 < w.num) ∨ y ∈ positive xs := by
  simp only [mem_positive, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨v,⟨rfl,rfl⟩ | h,hp⟩
    · exact Or.inl ⟨rfl,hp⟩
    · exact Or.inr ⟨v,h,hp⟩
  · rintro (⟨rfl,hp⟩ | ⟨v,h,hp⟩)
    · exact ⟨w,Or.inl ⟨rfl,rfl⟩,hp⟩
    · exact ⟨v,Or.inr h,hp⟩

theorem wsum_append (xs ys : List (X × NNQ)) (f : X → NNQ) :
    QEq (wsum (xs ++ ys) f) ((wsum xs f).add (wsum ys f)) := by
  induction xs with
  | nil => exact NNQ.eq_symm (NNQ.zero_add _)
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    exact NNQ.eq_trans (NNQ.add_congr (NNQ.eq_refl _) ih) (NNQ.eq_symm (NNQ.add_assoc ..))

theorem wsum_scale (w : NNQ) (xs : List (X × NNQ)) (f : X → NNQ) :
    QEq (wsum (scaleAtoms w xs) f) (w.mul (wsum xs f)) := by
  induction xs with
  | nil => exact NNQ.eq_symm (NNQ.mul_zero _)
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    exact NNQ.eq_trans (NNQ.add_congr (NNQ.mul_assoc ..) ih) (NNQ.eq_symm (NNQ.mul_add ..))

theorem wsum_map (xs : List (X × NNQ)) (g : X → Y) (f : Y → NNQ) :
    wsum (xs.map fun (x,w) => (g x,w)) f = wsum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp only [List.map_cons, wsum, ih]

theorem wsum_bind (xs : List (X × NNQ)) (g : X → List (Y × NNQ)) (f : Y → NNQ) :
    QEq (wsum (bindAtoms xs g) f) (wsum xs (fun x => wsum (g x) f)) := by
  induction xs with
  | nil => exact NNQ.eq_refl _
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    exact NNQ.eq_trans (wsum_append ..) (NNQ.add_congr (wsum_scale ..) ih)

private theorem mul_eq_zero_of_not_pos {w : NNQ} (hp : ¬ 0 < w.num) (a : NNQ) :
    QEq (w.mul a) NNQ.zero := by
  apply (NNQ.eq_zero_iff _).mpr
  change w.num * a.num = 0
  rw [Nat.eq_zero_of_not_pos hp, Nat.zero_mul]

theorem wsum_le {xs : List (X × NNQ)} {f g : X → NNQ}
    (h : ∀ x ∈ positive xs, f x ≤ g x) : wsum xs f ≤ wsum xs g := by
  induction xs with
  | nil => exact NNQ.le_refl _
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    apply NNQ.add_le_add
    · by_cases hp : 0 < w.num
      · exact NNQ.mul_le_mul_left (h x ((positive_cons ..).mpr (Or.inl ⟨rfl,hp⟩))) w
      · exact NNQ.le_of_eq (NNQ.eq_trans (mul_eq_zero_of_not_pos hp _) (NNQ.eq_symm (mul_eq_zero_of_not_pos hp _)))
    · exact ih fun y hy => h y ((positive_cons ..).mpr (Or.inr hy))

theorem wsum_congr {xs : List (X × NNQ)} {f g : X → NNQ}
    (h : ∀ x ∈ positive xs, QEq (f x) (g x)) : QEq (wsum xs f) (wsum xs g) :=
  NNQ.eq_of_le_of_le (wsum_le fun x hx => NNQ.le_of_eq (h x hx))
    (wsum_le fun x hx => NNQ.le_of_eq (NNQ.eq_symm (h x hx)))

theorem wsum_eq_iff {xs : List (X × NNQ)} {f g : X → NNQ}
    (h : ∀ x ∈ positive xs, f x ≤ g x) :
    QEq (wsum xs f) (wsum xs g) ↔ ∀ x ∈ positive xs, QEq (f x) (g x) := by
  refine ⟨?_, wsum_congr⟩
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    have tail : ∀ y ∈ positive xs, f y ≤ g y := fun y hy => h y ((positive_cons ..).mpr (Or.inr hy))
    have head : w.mul (f x) ≤ w.mul (g x) := by
      by_cases hp : 0 < w.num
      · exact NNQ.mul_le_mul_left (h x ((positive_cons ..).mpr (Or.inl ⟨rfl,hp⟩))) w
      · exact NNQ.le_of_eq (NNQ.eq_trans (mul_eq_zero_of_not_pos hp _) (NNQ.eq_symm (mul_eq_zero_of_not_pos hp _)))
    intro he y hy
    have rev : (w.mul (g x)).add (wsum xs g) ≤ (w.mul (f x)).add (wsum xs f) :=
      NNQ.le_of_eq (NNQ.eq_symm he)
    rcases (positive_cons ..).mp hy with ⟨hyx,hp⟩ | ht
    · subst y
      apply NNQ.eq_of_le_of_le (h x hy)
      apply (NNQ.mul_le_mul_left_iff hp).mp
      exact (NNQ.add_le_add_right_iff (wsum xs f)).mp
        (NNQ.le_trans (NNQ.add_le_add (NNQ.le_refl _) (wsum_le tail)) rev)
    · apply ih tail _ y ht
      apply NNQ.eq_of_le_of_le (wsum_le tail)
      apply (NNQ.add_le_add_right_iff (w.mul (f x))).mp
      exact NNQ.le_trans (NNQ.le_of_eq (NNQ.add_comm ..))
        (NNQ.le_trans (NNQ.add_le_add head (NNQ.le_refl _))
          (NNQ.le_trans rev (NNQ.le_of_eq (NNQ.add_comm ..))))

theorem wsum_pos_iff (xs : List (X × NNQ)) (f : X → NNQ) :
    0 < (wsum xs f).num ↔ ∃ x ∈ positive xs, 0 < (f x).num := by
  induction xs with
  | nil => simp [wsum, NNQ.zero, positive]
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    simp only [wsum, NNQ.add_pos_iff, NNQ.mul_pos_iff, ih, positive_cons]
    constructor
    · rintro (⟨hw,hf⟩ | ⟨y,hy,hf⟩)
      · exact ⟨x,Or.inl ⟨rfl,hw⟩,hf⟩
      · exact ⟨y,Or.inr hy,hf⟩
    · rintro ⟨y,⟨rfl,hw⟩ | hy,hf⟩
      · exact Or.inl ⟨hw,hf⟩
      · exact Or.inr ⟨y,hy,hf⟩

theorem wsum_add (xs : List (X × NNQ)) (f g : X → NNQ) :
    QEq (wsum xs (fun x => (f x).add (g x))) ((wsum xs f).add (wsum xs g)) := by
  induction xs with
  | nil => exact NNQ.eq_symm (NNQ.add_zero _)
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    refine NNQ.eq_trans (NNQ.add_congr (NNQ.mul_add ..) ih) ?_
    simp only [wsum]
    generalize w.mul (f x) = a, w.mul (g x) = b, wsum xs f = c, wsum xs g = d
    calc
      (a.add b).add (c.add d) ≈ₙ a.add (b.add (c.add d)) := NNQ.add_assoc ..
      _ ≈ₙ a.add ((b.add c).add d) := NNQ.add_congr (NNQ.eq_refl _) (NNQ.eq_symm (NNQ.add_assoc ..))
      _ ≈ₙ a.add ((c.add b).add d) := NNQ.add_congr (NNQ.eq_refl _) (NNQ.add_congr (NNQ.add_comm ..) (NNQ.eq_refl _))
      _ ≈ₙ a.add (c.add (b.add d)) := NNQ.add_congr (NNQ.eq_refl _) (NNQ.add_assoc ..)
      _ ≈ₙ (a.add c).add (b.add d) := NNQ.eq_symm (NNQ.add_assoc ..)

end Dist

structure Dist (X : Type u) where
  atoms : List (X × NNQ)
  total : NNQ.Eq (wsum atoms (fun _ => NNQ.one)) NNQ.one

namespace Dist

def expect (d : Dist X) (f : X → NNQ) : NNQ := wsum d.atoms f

def pure (x : X) : Dist X :=
  ⟨[(x,NNQ.one)], NNQ.eq_trans (NNQ.add_zero _) (NNQ.mul_one _)⟩

def map (f : X → Y) (d : Dist X) : Dist Y :=
  ⟨d.atoms.map fun (x,w) => (f x,w), by rw [wsum_map]; exact d.total⟩

theorem map_map (g : Y → Z) (f : X → Y) (d : Dist X) :
    (d.map f).map g = d.map (fun x => g (f x)) := by
  cases d
  simp only [map, List.map_map, Function.comp_def]

theorem map_id (d : Dist X) : d.map (fun x => x) = d := by
  cases d
  simp only [map, mk.injEq, Prod.eta]
  exact List.map_id _

theorem map_pure (f : X → Y) (x : X) : (pure x).map f = pure (f x) := rfl

def bind (d : Dist X) (g : X → Dist Y) : Dist Y :=
  ⟨bindAtoms d.atoms (fun x => (g x).atoms),
    NNQ.eq_trans (wsum_bind ..) (NNQ.eq_trans (wsum_congr fun x _ => (g x).total) d.total)⟩

/-- Explicit normalization of a positive unnormalized mass. -/
def normalize (xs : List (X × NNQ)) (h : 0 < (wsum xs (fun _ => NNQ.one)).num) : Dist X :=
  let t := wsum xs (fun _ => NNQ.one)
  ⟨scaleAtoms ⟨t.den,t.num,h⟩ xs,
    NNQ.eq_trans (wsum_scale ..) (NNQ.eq_trans (NNQ.mul_comm ..) (NNQ.div_self t h))⟩

def support (d : Dist X) : List X := positive d.atoms

theorem mem_support {d : Dist X} {x : X} :
    x ∈ d.support ↔ ∃ w, (x,w) ∈ d.atoms ∧ 0 < w.num := mem_positive

theorem mem_support_pure {x y : X} : y ∈ (pure x).support ↔ y = x := by
  simp [support, pure, positive, NNQ.one]

theorem mem_support_map {d : Dist X} {f : X → Y} {y : Y} :
    y ∈ (d.map f).support ↔ ∃ x ∈ d.support, f x = y := mem_positive_map

theorem mem_support_bind {d : Dist X} {g : X → Dist Y} {y : Y} :
    y ∈ (d.bind g).support ↔ ∃ x ∈ d.support, y ∈ (g x).support :=
  mem_positive_bind (xs := d.atoms) (g := fun x => (g x).atoms)

theorem expect_pure (x : X) (f : X → NNQ) : QEq ((pure x).expect f) (f x) :=
  NNQ.eq_trans (NNQ.add_zero _) (NNQ.one_mul _)

private theorem wsum_const (xs : List (X × NNQ)) (q : NNQ) :
    QEq (wsum xs (fun _ => q)) (q.mul (wsum xs (fun _ => NNQ.one))) := by
  induction xs with
  | nil => exact NNQ.eq_symm (NNQ.mul_zero _)
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    simp only [wsum]
    exact NNQ.eq_trans (NNQ.add_congr
      (NNQ.eq_trans (NNQ.mul_comm w q) (NNQ.mul_congr (NNQ.eq_refl q) (NNQ.eq_symm (NNQ.mul_one w))))
      ih) (NNQ.eq_symm (NNQ.mul_add ..))

theorem expect_const (d : Dist X) (q : NNQ) : QEq (d.expect fun _ => q) q :=
  NNQ.eq_trans (wsum_const d.atoms q)
    (NNQ.eq_trans (NNQ.mul_congr (NNQ.eq_refl q) d.total) (NNQ.mul_one q))

theorem expect_map (d : Dist X) (f : X → Y) (g : Y → NNQ) :
    (d.map f).expect g = d.expect (fun x => g (f x)) := wsum_map ..

theorem expect_bind (d : Dist X) (f : X → Dist Y) (g : Y → NNQ) :
    QEq ((d.bind f).expect g) (d.expect fun x => (f x).expect g) :=
  wsum_bind d.atoms (fun x => (f x).atoms) g

theorem expect_le {d : Dist X} {f g : X → NNQ} (h : ∀ x ∈ d.support, f x ≤ g x) :
    d.expect f ≤ d.expect g := wsum_le h

theorem expect_congr {d : Dist X} {f g : X → NNQ} (h : ∀ x ∈ d.support, QEq (f x) (g x)) :
    QEq (d.expect f) (d.expect g) := wsum_congr h

theorem expect_add (d : Dist X) (f g : X → NNQ) :
    QEq (d.expect fun x => (f x).add (g x)) ((d.expect f).add (d.expect g)) := wsum_add ..

theorem expect_le_one {d : Dist X} {f : X → NNQ} (h : ∀ x ∈ d.support, f x ≤ NNQ.one) :
    d.expect f ≤ NNQ.one := NNQ.le_trans (expect_le h) (NNQ.le_of_eq d.total)

theorem expect_eq_one_iff {d : Dist X} {f : X → NNQ} (h : ∀ x ∈ d.support, f x ≤ NNQ.one) :
    QEq (d.expect f) NNQ.one ↔ ∀ x ∈ d.support, QEq (f x) NNQ.one :=
  ⟨fun he => (wsum_eq_iff h).mp (NNQ.eq_trans he (NNQ.eq_symm d.total)),
    fun he => NNQ.eq_trans (wsum_congr he) d.total⟩

theorem expect_pos_iff (d : Dist X) (f : X → NNQ) :
    NNQ.zero < d.expect f ↔ ∃ x ∈ d.support, NNQ.zero < f x := by
  simp only [NNQ.pos_iff, expect, support, wsum_pos_iff]

theorem exists_mem_support (d : Dist X) : ∃ x, x ∈ d.support := by
  have hp : NNQ.zero < d.expect (fun _ => NNQ.one) :=
    NNQ.lt_of_lt_of_le (by decide) (NNQ.le_of_eq (NNQ.eq_symm d.total))
  obtain ⟨x,hx,_⟩ := (d.expect_pos_iff _).mp hp
  exact ⟨x,hx⟩

/-- Law equality, independent of atom order, repetitions and zero weights.
Keep positive membership explicit so it can be used on carriers without decidable equality. -/
structure Same (d e : Dist X) : Prop where
  expect_eq : ∀ f, QEq (d.expect f) (e.expect f)
  mem_support_iff : ∀ x, x ∈ d.support ↔ x ∈ e.support

theorem Same.refl (d : Dist X) : Same d d := ⟨fun _ => NNQ.eq_refl _, fun _ => Iff.rfl⟩

theorem Same.symm {d e : Dist X} (h : Same d e) : Same e d :=
  ⟨fun f => NNQ.eq_symm (h.expect_eq f), fun x => (h.mem_support_iff x).symm⟩

theorem Same.trans {d e b : Dist X} (h : Same d e) (j : Same e b) : Same d b :=
  ⟨fun f => NNQ.eq_trans (h.expect_eq f) (j.expect_eq f),
    fun x => (h.mem_support_iff x).trans (j.mem_support_iff x)⟩

private theorem wsum_reduce (xs : List (X × NNQ)) (f : X → NNQ) :
    QEq (wsum (xs.map fun (x,w) => (x,w.reduce)) f) (wsum xs f) := by
  induction xs with
  | nil => exact NNQ.eq_refl _
  | cons p xs ih =>
    obtain ⟨x,w⟩ := p
    exact NNQ.add_congr (NNQ.mul_congr (NNQ.reduce_eq w) (NNQ.eq_refl _)) ih

/-- Reduce each rational weight, without coalescing or reordering atoms. -/
def reduce (d : Dist X) : Dist X :=
  ⟨d.atoms.map fun (x,w) => (x,w.reduce), NNQ.eq_trans (wsum_reduce ..) d.total⟩

theorem reduce_same (d : Dist X) : Same d.reduce d := by
  refine ⟨wsum_reduce d.atoms, ?_⟩
  intro x
  change x ∈ positive (d.atoms.map fun (y,w) => (y,w.reduce)) ↔ x ∈ positive d.atoms
  induction d.atoms with
  | nil => exact Iff.rfl
  | cons p xs ih =>
    obtain ⟨y,w⟩ := p
    have he := NNQ.reduce_eq w
    have hp : 0 < w.reduce.num ↔ 0 < w.num := by
      rw [← NNQ.pos_iff w.reduce, ← NNQ.pos_iff w]
      exact ⟨fun h => NNQ.lt_of_lt_of_le h (NNQ.le_of_eq he),
        fun h => NNQ.lt_of_lt_of_le h (NNQ.le_of_eq (NNQ.eq_symm he))⟩
    simp only [List.map_cons, positive_cons, hp, ih]

end Dist
end Core3
