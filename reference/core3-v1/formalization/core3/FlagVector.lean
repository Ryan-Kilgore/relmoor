namespace SourceOracle.Contracts.FlagVector

/-- Evaluate every cell; equality uses function extensionality only in proofs. -/
def decEq (n : Nat) : DecidableEq (Fin n → Bool) := fun f g =>
  let test := (List.finRange n).all fun i => decide (f i = g i)
  if h : test = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))
  else isFalse (fun eq => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun eq i)))

private def cons (b : Bool) (f : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases b f

def all : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => (all n).map (cons false) ++ (all n).map (cons true)

theorem complete (f : Fin n → Bool) : f ∈ all n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let tail := fun i : Fin n => f i.succ
    have split : cons (f 0) tail = f := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [cons]
      · simp [cons, tail]
    cases h : f 0 with
    | false =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨tail,ih tail,h ▸ split⟩
    | true =>
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨tail,ih tail,h ▸ split⟩

theorem length_all (n : Nat) : (all n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [all,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

private theorem cons_injective (h : cons b f = cons b g) : f = g :=
  funext fun i => by simpa [cons] using congrFun h i.succ

theorem nodup_all (n : Nat) : (all n).Nodup := by
  induction n with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩
  | succ n ih =>
    have map_nodup (b : Bool) : ((all n).map (cons b)).Nodup :=
      List.pairwise_map.mpr (ih.imp fun h eq => h (cons_injective eq))
    refine List.nodup_append.mpr ⟨map_nodup false,map_nodup true,?_⟩
    intro x hx y hy eq
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hy
    have bad := congrFun eq 0
    simp [cons] at bad

end SourceOracle.Contracts.FlagVector
