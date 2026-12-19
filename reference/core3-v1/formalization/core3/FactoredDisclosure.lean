import SynthesisComplete

namespace SourceOracle.FactoredDisclosure
open Synthesis

variable {S T A B O P : Type*}
variable [DecidableEq S] [DecidableEq T] [DecidableEq O] [DecidableEq P]

def rect (xs : List S) (ys : List T) : List (S × T) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

omit [DecidableEq S] [DecidableEq T] in
@[simp] theorem mem_rect {xs : List S} {ys : List T} {x : S} {y : T} :
    (x,y) ∈ rect xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [rect]

def product (e : Enumeration S A O) (f : Enumeration T B P) :
    Enumeration (S × T) (A × B) (O × P) where
  permitted s a := e.permitted s.1 a.1 && f.permitted s.2 a.2
  successors s a := (e.successors s.1 a.1).flatMap fun p =>
    (f.successors s.2 a.2).map fun q => ((p.1,q.1),(p.2,q.2))

omit [DecidableEq S] [DecidableEq T] [DecidableEq O] [DecidableEq P] in
@[simp] theorem mem_product_row (e : Enumeration S A O) (f : Enumeration T B P)
    (s : S) (t : T) (a : A) (b : B) (o : O) (p : P) (x : S) (y : T) :
    ((o,p),(x,y)) ∈ (product e f).successors (s,t) (a,b) ↔
      (o,x) ∈ e.successors s a ∧ (p,y) ∈ f.successors t b := by
  simp [product]

/-- Equality of sets represented by lists, without assuming a particular list order. -/
theorem post_rect (e : Enumeration S A O) (f : Enumeration T B P)
    (states : List S) (states' : List T) (xs : List S) (ys : List T)
    (a : A) (b : B) (o : O) (p : P) (x : S) (y : T) :
    (x,y) ∈ postList (product e f) (rect states states') (rect xs ys) (a,b) (o,p) ↔
      x ∈ postList e states xs a o ∧ y ∈ postList f states' ys b p := by
  simp only [mem_postList, mem_rect]
  constructor
  · rintro ⟨⟨hx,hy⟩, ⟨⟨s,t⟩, hst, edge⟩⟩
    obtain ⟨hs,ht⟩ := mem_rect.mp hst
    obtain ⟨he,hf⟩ := (mem_product_row e f s t a b o p x y).mp edge
    exact ⟨⟨hx,s,hs,he⟩, ⟨hy,t,ht,hf⟩⟩
  · rintro ⟨⟨hx,s,hs,he⟩, ⟨hy,t,ht,hf⟩⟩
    exact ⟨⟨hx,hy⟩, ⟨(s,t), mem_rect.mpr ⟨hs,ht⟩,
      (mem_product_row e f s t a b o p x y).mpr ⟨he,hf⟩⟩⟩

theorem canon_rect (ss : List S) (ts : List T) (xs : List S) (ys : List T) :
    canon (rect ss ts) (rect xs ys) = rect (canon ss xs) (canon ts ys) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have head : canon (ts.map (fun y => (s,y))) (rect xs ys) =
        if s ∈ xs then (canon ts ys).map (fun y => (s,y)) else [] := by
      by_cases h : s ∈ xs <;> simp [canon, List.filter_map, Function.comp_def, h]
    change canon (ts.map (fun y => (s,y)) ++ rect ss ts) (rect xs ys) = _
    rw [show canon (ts.map (fun y => (s,y)) ++ rect ss ts) (rect xs ys) =
      canon (ts.map (fun y => (s,y))) (rect xs ys) ++ canon (rect ss ts) (rect xs ys) from
      List.filter_append _ _, head, ih]
    by_cases h : s ∈ xs <;> simp [canon, h, rect]

theorem post_rect_eq (e : Enumeration S A O) (f : Enumeration T B P)
    (ss : List S) (ts : List T) (xs : List S) (ys : List T)
    (a : A) (b : B) (o : O) (p : P) :
    postList (product e f) (rect ss ts) (rect xs ys) (a,b) (o,p) =
      rect (postList e ss xs a o) (postList f ts ys b p) := by
  have same := canon_congr (states := rect ss ts)
    (fun ⟨x,y⟩ _ => (post_rect e f ss ts xs ys a b o p x y).trans mem_rect.symm)
  rw [postList_canonical, canon_rect, postList_canonical, postList_canonical] at same
  exact same

omit [DecidableEq S] [DecidableEq T] [DecidableEq O] [DecidableEq P] in
theorem ready_product (e : Enumeration S A O) (f : Enumeration T B P)
    (s : S) (t : T) (a : A) (b : B) :
    readyTest ((product e f).permitted (s,t) (a,b))
        ((product e f).successors (s,t) (a,b)) = true ↔
      readyTest (e.permitted s a) (e.successors s a) = true ∧
      readyTest (f.permitted t b) (f.successors t b) = true := by
  have rows : (∃ z, z ∈ (product e f).successors (s,t) (a,b)) ↔
      (∃ z, z ∈ e.successors s a) ∧ (∃ z, z ∈ f.successors t b) := by
    constructor
    · rintro ⟨⟨⟨o,p⟩,⟨x,y⟩⟩, h⟩
      obtain ⟨he,hf⟩ := (mem_product_row e f s t a b o p x y).mp h
      exact ⟨⟨(o,x),he⟩, ⟨(p,y),hf⟩⟩
    · rintro ⟨⟨⟨o,x⟩,hx⟩, ⟨⟨p,y⟩,hy⟩⟩
      exact ⟨((o,p),(x,y)), (mem_product_row e f s t a b o p x y).mpr ⟨hx,hy⟩⟩
  change readyTest (e.permitted s a && f.permitted t b)
      ((product e f).successors (s,t) (a,b)) = true ↔ _
  simp only [readyTest, Bool.and_eq_true, List.any_eq_true, and_true, rows]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,
    fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

omit [DecidableEq S] [DecidableEq T] [DecidableEq O] [DecidableEq P] in
theorem readiness_rect (e : Enumeration S A O) (f : Enumeration T B P)
    (xs : List S) (ys : List T) (a : A) (b : B) (hx : xs ≠ []) (hy : ys ≠ []) :
    (∀ z ∈ rect xs ys, readyTest ((product e f).permitted z (a,b))
      ((product e f).successors z (a,b)) = true) ↔
    (∀ s ∈ xs, readyTest (e.permitted s a) (e.successors s a) = true) ∧
    (∀ t ∈ ys, readyTest (f.permitted t b) (f.successors t b) = true) := by
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil xs hx
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil ys hy
  constructor
  · intro h
    exact ⟨fun x hx => (ready_product e f x t a b).mp (h (x,t) (mem_rect.mpr ⟨hx,ht⟩)) |>.1,
      fun y hy => (ready_product e f s y a b).mp (h (s,y) (mem_rect.mpr ⟨hs,hy⟩)) |>.2⟩
  · rintro ⟨h,k⟩ ⟨x,y⟩ hz
    exact (ready_product e f x y a b).mpr ⟨h x (mem_rect.mp hz).1, k y (mem_rect.mp hz).2⟩

omit [DecidableEq S] [DecidableEq T] in
private theorem rect_live {xs : List S} {ys : List T} (hx : xs ≠ []) (hy : ys ≠ []) :
    rect xs ys ≠ [] := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hx
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hy
  exact List.ne_nil_of_mem (mem_rect.mpr ⟨hx,hy⟩)

private theorem live_post {e : Enumeration S A O} {ss xs : List S} {as : List A} {a : A}
    (closed : ClosedStates e ss as) (ha : a ∈ as) (hx : xs ∈ allNonemptyBeliefs ss)
    (ready : ∀ s ∈ xs, readyTest (e.permitted s a) (e.successors s a) = true) :
    ∃ o, postList e ss xs a o ≠ [] := by
  obtain ⟨hc, hn⟩ := mem_allNonemptyBeliefs.mp hx
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ hn
  have hr := ready s hs
  simp only [readyTest, Bool.and_eq_true, List.any_eq_true] at hr
  obtain ⟨⟨o,t⟩,he,_⟩ := hr.2
  have hss := (mem_canon.mp (hc.symm ▸ hs)).1
  exact ⟨o,List.ne_nil_of_mem (mem_postList.mpr ⟨closed s hss a ha (o,t) he,s,hs,he⟩)⟩

/-- Centralized control cannot gain a safety win from joint observations
when all rows, permissions, commands and the nonempty initial belief factor. -/
theorem win_rect {e : Enumeration S A O} {f : Enumeration T B P}
    {ss xs : List S} {ts ys : List T} {as : List A} {bs : List B}
    (ce : ClosedStates e ss as) (cf : ClosedStates f ts bs)
    (hx : xs ∈ allNonemptyBeliefs ss) (hy : ys ∈ allNonemptyBeliefs ts) :
    rect xs ys ∈ win (product e f) (rect ss ts) (rect as bs) ↔
      xs ∈ win e ss as ∧ ys ∈ win f ts bs := by
  have peel {X Y} (hX : X ∈ allNonemptyBeliefs ss) (hY : Y ∈ allNonemptyBeliefs ts)
      (h : rect X Y ∈ win (product e f) (rect ss ts) (rect as bs)) :
      ∃ a ∈ as, ∃ b ∈ bs,
        (∀ s ∈ X, readyTest (e.permitted s a) (e.successors s a) = true) ∧
        (∀ t ∈ Y, readyTest (f.permitted t b) (f.successors t b) = true) ∧
        ∀ o p, (postList e ss X a o) ≠ [] → (postList f ts Y b p) ≠ [] →
          rect (postList e ss X a o) (postList f ts Y b p) ∈
            win (product e f) (rect ss ts) (rect as bs) := by
    obtain ⟨⟨a,b⟩,hab,hm⟩ := win_moves h
    obtain ⟨ha,hb⟩ := mem_rect.mp hab
    obtain ⟨ready,post⟩ := moveOK_iff.mp hm
    obtain ⟨rx,ry⟩ := (readiness_rect e f X Y a b
      (mem_allNonemptyBeliefs.mp hX).2 (mem_allNonemptyBeliefs.mp hY).2).mp ready
    refine ⟨a,ha,b,hb,rx,ry,fun o p h₁ h₂ => ?_⟩
    have live : postList (product e f) (rect ss ts) (rect X Y) (a,b) (o,p) ≠ [] := by
      rw [post_rect_eq]
      exact rect_live h₁ h₂
    rw [← post_rect_eq]
    exact post (o,p) live
  constructor
  · intro h
    constructor
    · let Q := fun X => X ∈ allNonemptyBeliefs ss ∧ ∃ Y ∈ allNonemptyBeliefs ts,
        rect X Y ∈ win (product e f) (rect ss ts) (rect as bs)
      apply win_contains Q (fun _ h => h.1) _ xs ⟨hx,ys,hy,h⟩
      rintro X ⟨hX,Y,hY,hw⟩
      obtain ⟨a,ha,b,hb,rX,rY,posts⟩ := peel hX hY hw
      obtain ⟨p,hp⟩ := live_post cf hb hY rY
      exact ⟨a,ha,rX,fun o ho => ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,ho⟩,
        _,mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hp⟩,posts o p ho hp⟩⟩
    · let Q := fun Y => Y ∈ allNonemptyBeliefs ts ∧ ∃ X ∈ allNonemptyBeliefs ss,
        rect X Y ∈ win (product e f) (rect ss ts) (rect as bs)
      apply win_contains Q (fun _ h => h.1) _ ys ⟨hy,xs,hx,h⟩
      rintro Y ⟨hY,X,hX,hw⟩
      obtain ⟨a,ha,b,hb,rX,rY,posts⟩ := peel hX hY hw
      obtain ⟨o,ho⟩ := live_post ce ha hX rX
      exact ⟨b,hb,rY,fun p hp => ⟨mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,hp⟩,
        _,mem_allNonemptyBeliefs.mpr ⟨postList_canonical ..,ho⟩,posts o p ho hp⟩⟩
  · rintro ⟨wX,wY⟩
    let Q := fun Z => ∃ X ∈ win e ss as, ∃ Y ∈ win f ts bs, Z = rect X Y
    apply win_contains Q _ _ _ ⟨xs,wX,ys,wY,rfl⟩
    · rintro _ ⟨X,hX,Y,hY,rfl⟩
      obtain ⟨cX,nX⟩ := mem_allNonemptyBeliefs.mp ((win_sublist e ss as).subset hX)
      obtain ⟨cY,nY⟩ := mem_allNonemptyBeliefs.mp ((win_sublist f ts bs).subset hY)
      exact mem_allNonemptyBeliefs.mpr ⟨by rw [canon_rect,cX,cY],rect_live nX nY⟩
    · rintro _ ⟨X,hX,Y,hY,rfl⟩
      obtain ⟨a,ha,hA⟩ := win_moves hX
      obtain ⟨b,hb,hB⟩ := win_moves hY
      obtain ⟨rX,pX⟩ := moveOK_iff.mp hA
      obtain ⟨rY,pY⟩ := moveOK_iff.mp hB
      have nX := (mem_allNonemptyBeliefs.mp ((win_sublist e ss as).subset hX)).2
      have nY := (mem_allNonemptyBeliefs.mp ((win_sublist f ts bs).subset hY)).2
      refine ⟨(a,b),mem_rect.mpr ⟨ha,hb⟩,
        (readiness_rect e f X Y a b nX nY).mpr ⟨rX,rY⟩,?_⟩
      rintro ⟨o,p⟩ h
      have eq := post_rect_eq e f ss ts X Y a b o p
      obtain ⟨⟨u,v⟩,hm⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨hu,hv⟩ := mem_rect.mp (eq ▸ hm)
      exact ⟨_,pX o (List.ne_nil_of_mem hu),_,pY p (List.ne_nil_of_mem hv),eq⟩

/-- A word contains the jointly executed command and jointly observed output. -/
def wordPost (e : Enumeration S A O) (states : List S) : List S → List (A × O) → List S
  | xs, [] => xs
  | xs, (a,o) :: w => wordPost e states (postList e states xs a o) w

theorem post_congr (e : Enumeration S A O) (states xs ys : List S) (a : A) (o : O)
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    postList e states xs a o = postList e states ys a o := by
  rw [← postList_canonical e states xs a o, ← postList_canonical e states ys a o]
  apply canon_congr
  intro x hx
  simp only [mem_postList]
  constructor <;> rintro ⟨ht,s,hs,edge⟩
  · exact ⟨ht,s,(h s).mp hs,edge⟩
  · exact ⟨ht,s,(h s).mpr hs,edge⟩

theorem word_congr (e : Enumeration S A O) (states xs ys : List S)
    (w : List (A × O)) (h : ∀ x, x ∈ xs ↔ x ∈ ys) (x : S) :
    x ∈ wordPost e states xs w ↔ x ∈ wordPost e states ys w := by
  cases w with
  | nil => exact h x
  | cons z w =>
    simp only [wordPost]
    rw [post_congr e states xs ys z.1 z.2 h]

theorem word_rect (e : Enumeration S A O) (f : Enumeration T B P)
    (states : List S) (states' : List T) (xs : List S) (ys : List T)
    (w : List ((A × B) × (O × P))) (x : S) (y : T) :
    (x,y) ∈ wordPost (product e f) (rect states states') (rect xs ys) w ↔
      x ∈ wordPost e states xs (w.map fun z => (z.1.1,z.2.1)) ∧
      y ∈ wordPost f states' ys (w.map fun z => (z.1.2,z.2.2)) := by
  induction w generalizing xs ys with
  | nil => simp [wordPost]
  | cons z w ih =>
    rcases z with ⟨⟨a,b⟩,⟨o,p⟩⟩
    simp only [List.map_cons, wordPost]
    have h : ∀ z, z ∈ postList (product e f) (rect states states')
        (rect xs ys) (a,b) (o,p) ↔
        z ∈ rect (postList e states xs a o) (postList f states' ys b p) := by
      rintro ⟨u,v⟩
      exact (post_rect e f states states' xs ys a b o p u v).trans mem_rect.symm
    exact (word_congr (product e f) (rect states states') _ _ w h (x,y)).trans
      (ih _ _)

theorem belief_count (ss : List S) :
    (allNonemptyBeliefs ss).length ≤ 2 ^ ss.length := by
  unfold allNonemptyBeliefs
  refine (List.length_filter_le ..).trans ?_
  rw [List.length_map, List.length_sublists]
  exact Nat.pow_le_pow_right Nat.zero_lt_two (List.dedup_sublist ss).length_le

theorem local_presentation_bound (ss : List S) (ts : List T)
    (_hs : ss.Nodup) (_ht : ts.Nodup) :
    (allNonemptyBeliefs ss).length + (allNonemptyBeliefs ts).length ≤
      2 ^ ss.length + 2 ^ ts.length :=
  Nat.add_le_add (belief_count ss) (belief_count ts)

/-- Sum bounds the sizes of the local belief lists, not their joint memory. -/
theorem local_bounds (e : Enumeration S A O) (f : Enumeration T B P)
    (ss : List S) (ts : List T) (as : List A) (bs : List B)
    (_hs : ss.Nodup) (_ht : ts.Nodup) :
    (win e ss as).length + (win f ts bs).length ≤ 2 ^ ss.length + 2 ^ ts.length :=
  Nat.add_le_add (win_length_le e ss as) (win_length_le f ts bs)

omit [DecidableEq S] [DecidableEq T] in
theorem rect_length (ss : List S) (ts : List T) :
    (rect ss ts).length = ss.length * ts.length := by
  induction ss with
  | nil => simp [rect]
  | cons s ss ih =>
    change (ts.map (fun y => (s,y)) ++ rect ss ts).length = (ss.length + 1) * ts.length
    rw [List.length_append, List.length_map, ih, Nat.add_mul]
    simp [Nat.add_comm]

theorem global_bound (e : Enumeration S A O) (f : Enumeration T B P)
    (ss : List S) (ts : List T) (cmds : List (A × B))
    (_hs : ss.Nodup) (_ht : ts.Nodup) :
    (win (product e f) (rect ss ts) cmds).length ≤ 2 ^ (ss.length * ts.length) := by
  simpa [rect_length] using win_length_le (product e f) (rect ss ts) cmds

theorem global_presentation_bound (ss : List S) (ts : List T)
    (_hs : ss.Nodup) (_ht : ts.Nodup) :
    (allNonemptyBeliefs (rect ss ts)).length ≤ 2 ^ (ss.length * ts.length) := by
  simpa [rect_length] using belief_count (rect ss ts)

/-- Composition keeps both actual local controller memories. -/
def controllerProduct {M N : Type*} (c : Core3.Moore A O M) (d : Core3.Moore B P N) :
    Core3.Moore (A × B) (O × P) (M × N) where
  move q := (c.move q.1,d.move q.2)
  update q o := (c.update q.1 o.1,d.update q.2 o.2)

def certProduct {M N : Type*} (c : List (S × M)) (d : List (T × N)) :
    List ((S × T) × (M × N)) :=
  (rect c d).map fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))

omit [DecidableEq S] [DecidableEq T] in
theorem mem_certProduct {M N : Type*} {c : List (S × M)} {d : List (T × N)}
    {s : S} {t : T} {m : M} {n : N} :
    ((s,t),(m,n)) ∈ certProduct c d ↔ (s,m) ∈ c ∧ (t,n) ∈ d := by
  simp [certProduct, rect]

omit [DecidableEq S] [DecidableEq T] [DecidableEq O] [DecidableEq P] in
theorem invariant_product {M N : Type*}
    (e : Enumeration S A O) (f : Enumeration T B P)
    (c : Core3.Moore A O M) (d : Core3.Moore B P N)
    (cs : List (S × M)) (ds : List (T × N))
    (hc : CertificateInvariant e c cs) (hd : CertificateInvariant f d ds) :
    CertificateInvariant (product e f) (controllerProduct c d) (certProduct cs ds) := by
  rintro ⟨s,t⟩ ⟨m,n⟩ hm
  obtain ⟨hcs,hds⟩ := mem_certProduct.mp hm
  obtain ⟨rc,ec⟩ := hc s m hcs
  obtain ⟨rd,ed⟩ := hd t n hds
  refine ⟨(ready_product e f s t (c.move m) (d.move n)).mpr ⟨rc,rd⟩, ?_⟩
  rintro ⟨o,p⟩ ⟨x,y⟩ edge
  obtain ⟨he,hf⟩ := (mem_product_row e f s t (c.move m) (d.move n) o p x y).mp edge
  exact mem_certProduct.mpr ⟨ec o x he,ed p y hf⟩

/-- Synthesis composes soundly under exact joint correspondence and local closure. -/
theorem synthesized_product_safe
    {e : Enumeration S A O} {f : Enumeration T B P}
    {ss is : List S} {ts it : List T} {as : List A} {bs : List B}
    {r : Result S A O} {q : Result T B P}
    {src : Source (S × T) (A × B) (O × P)}
    (exactRows : Corresponds src (product e f))
    (ce : ClosedStates e ss as) (cf : ClosedStates f ts bs)
    (he : is ⊆ ss) (hf : it ⊆ ts)
    (hr : synthesize e ss as is = some r) (hq : synthesize f ts bs it = some q) :
    certifyInitial (product e f) (controllerProduct r.ctl q.ctl)
      (certProduct r.cert q.cert) (rect is it) (r.b0,q.b0) = true ∧
    ∀ z ∈ rect is it, ∀ k,
      Safe src (controllerProduct r.ctl q.ctl) k z (r.b0,q.b0) := by
  obtain ⟨ir,sr,_,_,_,_⟩ := synthesize_invariant ce he hr
  obtain ⟨iq,sq,_,_,_,_⟩ := synthesize_invariant cf hf hq
  have pass : certifyInitial (product e f) (controllerProduct r.ctl q.ctl)
      (certProduct r.cert q.cert) (rect is it) (r.b0,q.b0) = true := by
    apply certifyInitial_of_invariant (invariant_product e f r.ctl q.ctl r.cert q.cert ir iq)
    rintro ⟨s,t⟩ hz
    exact mem_certProduct.mpr ⟨sr s (mem_rect.mp hz).1, sq t (mem_rect.mp hz).2⟩
  exact ⟨pass, certifyInitial_sound exactRows _ _ pass⟩

namespace Examples

def bits : List Bool := [false,true]

def identity : Enumeration Bool Unit Unit where
  permitted _ _ := true
  successors s _ := [((),s)]

def correlated : List (Bool × Bool) := [(false,false),(true,true)]

theorem correlated_not_rectangular :
    (false,false) ∈ correlated ∧ (true,true) ∈ correlated ∧
      (false,true) ∉ correlated := by decide

/-- A joint sensor reports agreement, correlating independently updated states. -/
def coupledSensor : Enumeration (Bool × Bool) Unit Bool where
  permitted _ _ := true
  successors s _ := [(s.1 == s.2,s)]

theorem coupled_sensor_not_rectangular :
    (false,false) ∈ postList coupledSensor (rect bits bits) (rect bits bits) () true ∧
    (true,true) ∈ postList coupledSensor (rect bits bits) (rect bits bits) () true ∧
    (false,true) ∉ postList coupledSensor (rect bits bits) (rect bits bits) () true := by decide

def coupledPermission : Enumeration (Bool × Bool) (Unit × Unit) (Unit × Unit) where
  successors := (product identity identity).successors
  permitted s _ := s.1 == s.2

theorem permission_does_not_factor :
    identity.permitted false () = true ∧ identity.permitted true () = true ∧
    coupledPermission.permitted (false,true) ((),()) = false := by decide

/-- Erasing the scheduler tag unions a left toggle with a right toggle. -/
def hiddenScheduler : Enumeration (Bool × Bool) Unit Unit where
  permitted _ _ := true
  successors s _ := [((),(!s.1,s.2)), ((),(s.1,!s.2))]

theorem erased_scheduler_not_rectangular :
    (true,false) ∈ postList hiddenScheduler (rect bits bits) [(false,false)] () () ∧
    (false,true) ∈ postList hiddenScheduler (rect bits bits) [(false,false)] () () ∧
    (true,true) ∉ postList hiddenScheduler (rect bits bits) [(false,false)] () () := by decide

/-- Publicly selected interleavings have one fixed update, with the idle
coordinate unchanged; they do not exhibit the hidden-union counterexample. -/
def taggedScheduler : Enumeration (Bool × Bool) (Unit ⊕ Unit) (Unit ⊕ Unit) where
  permitted _ _ := true
  successors s a := match a with
    | .inl _ => [(.inl (),(!s.1,s.2))]
    | .inr _ => [(.inr (),(s.1,!s.2))]

theorem tagged_singletons :
    postList taggedScheduler (rect bits bits) [(false,false)] (.inl ()) (.inl ()) =
      rect [true] [false] ∧
    postList taggedScheduler (rect bits bits) [(false,false)] (.inr ()) (.inr ()) =
      rect [false] [true] := by decide

def blocked : Enumeration Bool Unit Unit where
  permitted _ _ := false
  successors s _ := [((),s)]

def asyncBlocked : Enumeration (Bool × Bool) (Unit ⊕ Unit) Unit where
  permitted _ a := match a with | .inl _ => false | .inr _ => true
  successors s _ := [((),s)]

def chooseRight : Core3.Moore (Unit ⊕ Unit) Unit Unit :=
  ⟨fun _ => .inr (), fun _ _ => ()⟩

/-- A publicly selected right step can run forever even though the left
factor is blocked, so synchronous readiness is not an asynchronous criterion. -/
theorem async_avoids_blocked :
    readyTest ((product blocked identity).permitted (false,false) ((),()))
      ((product blocked identity).successors (false,false) ((),())) = false ∧
    ∀ n, check asyncBlocked chooseRight n (false,false) () = true := by
  refine ⟨by decide, ?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [check, asyncBlocked, chooseRight, readyTest] using ih

end Examples

end SourceOracle.FactoredDisclosure
