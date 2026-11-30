import NativeBucketGeometry

/-! Physical concatenation of already measured block outputs. Each payload
callback may print the CP74 wire rows of one block; the collector drops the
outer record framing in its output. -/
namespace SharpETH.Compact.NativeBucket.Width.RawMenu
open Paper7 NativeDfsControl.Files ReductionLanguages
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)
abbrev W := List Bool

private theorem size_pair (a b : W) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

def frame (rs : List W) : W := serial rs
private theorem frame_cons (r : W) (rs : List W) :
    frame (r::rs)=pair r (frame rs) := by
  simp [frame,serial,NativeSupportNormalize.pair_cat]
private theorem frame_nil (rs : List W) : (frame rs).length=0 ↔ rs=[] := by
  cases rs with
  | nil => simp [frame,serial]
  | cons r rs => simp [frame_cons,size_pair]

structure Plan (A : Type) where
  Elem : A → Type
  base : A → W
  field : ∀ a, Elem a → W
  out : ∀ a, Elem a → W
  default : ∀ a, Elem a

def Plan.raw {A : Type} (p : Plan A) (s : Σ a, p.Elem a) :=
  pair (p.base s.1) (p.field s.1 s.2)

structure State {A : Type} (p : Plan A) where
  a : A
  todo : List (p.Elem a)
  acc : W

def State.src {A : Type} {p : Plan A} (s : State p) :=
  pair (p.base s.a) (pair (frame (s.todo.map (p.field s.a))) s.acc)

def State.next {A : Type} {p : Plan A} (s : State p) :=
  if s.todo.isEmpty then s else
    State.mk s.a s.todo.tail (s.acc++p.out s.a (s.todo.headD (p.default s.a)))

theorem step {A : Type} (q : Plan A)
    (z0 : Prints q.base (fun a=>q.field a (q.default a)))
    (call : Computes q.raw (fun s : Σ a,q.Elem a=>q.out s.1 s.2)) :
    Computes (fun s : State q=>false::s.src)
      (fun s=>s.todo.isEmpty::s.next.src) := by
  let src := fun s : State q=>false::s.src
  let p : Prints src State.src := dropOne (fun _=>false) State.src
  let box := p.second.first
  have tag : Prints src (fun s=>[s.todo.isEmpty]) := by
    apply (box.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (frame (s.todo.map (q.field s.a))).length=0 then [true] else [false])=[s.todo.isEmpty]
    cases s.todo with
    | nil => simp [frame,serial]
    | cons r rs =>
      have z : (frame (List.map (q.field s.a) (r::rs))).length≠0 := by
        rw [List.map_cons,frame_cons,size_pair];omega
      rw [if_neg z];rfl
  let p0 := (p.first.then_ (z0.reindex State.a)).both (constant src [])
  have rows : Prints src (fun s=>pair (q.field s.a (s.todo.headD (q.default s.a))) (frame (s.todo.tail.map (q.field s.a)))) := by
    apply (box.ifEmpty p0 box).congr
    · intro s
      change (if (frame (s.todo.map (q.field s.a))).length=0 then _ else frame (s.todo.map (q.field s.a)))=_
      cases s.todo with
      | nil => rfl
      | cons r rs =>
        rw [List.map_cons,frame_cons,if_neg (by rw [size_pair];omega)]
        rfl
  have vals := (p.first.both rows.first).computes.then_ (call.reindex (fun s : State q=>⟨s.a,s.todo.headD (q.default s.a)⟩))
  have next := p.first.computes.both (rows.second.computes.both
    (p.second.second.computes.append vals))
  apply (tag.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty box.computes p.computes next)).congr
  intro s
  change s.todo.isEmpty::(if (frame (s.todo.map (q.field s.a))).length=0 then s.src else
    pair (q.base s.a) (pair (frame (s.todo.tail.map (q.field s.a))) (s.acc++q.out s.a (s.todo.headD (q.default s.a)))))=_
  cases s with
  | mk a rs acc =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have z : (frame (List.map (q.field a) (r::rs))).length≠0 := by
        rw [List.map_cons,frame_cons,size_pair];omega
      rw [if_neg z];rfl

structure Job {A : Type} (p : Plan A) where
  a : A
  requests : List (p.Elem a)

def Job.src {A : Type} {p : Plan A} (u : Job p) :=
  pair (p.base u.a) (frame (u.requests.map (p.field u.a)))
def Job.out {A : Type} {p : Plan A} (u : Job p) := u.requests.flatMap (p.out u.a)
def Job.state {A : Type} {p : Plan A} (u : Job p) (j : Nat) : State p :=
  ⟨u.a,u.requests.drop j,(u.requests.take j).flatMap (p.out u.a)⟩

private theorem advance {A : Type} {p : Plan A} (u : Job p) (j : Nat) :
    (u.state j).next=u.state (j+1) := by
  by_cases h:j<u.requests.length
  · have e := List.drop_eq_getElem_cons h
    have he : (u.state j).todo.isEmpty=false := by change (u.requests.drop j).isEmpty=false;rw [e];rfl
    rw [State.next,if_neg (by simp [he])]
    change State.mk u.a (u.requests.drop j).tail
      ((u.requests.take j).flatMap _ ++ p.out u.a ((u.requests.drop j).headD (p.default u.a)))=_
    rw [e,Job.state,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_singleton]
    rfl
  · have le := Nat.le_of_not_gt h
    have he : (u.state j).todo.isEmpty=true := by
      change (u.requests.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [State.next,if_pos he]
    simp [Job.state,List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]

private theorem num (rs : List W) : rs.length≤(frame rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih => rw [frame_cons,size_pair,List.length_cons];omega

private theorem cut (rs : List W) (j : Nat) : (frame (rs.drop j)).length≤(frame rs).length := by
  induction rs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      rw [List.drop_succ_cons,frame_cons,size_pair]
      exact (ih j).trans (Nat.le_add_left ..)

private theorem payload_le (rs : List W) (r : W) (h : r∈rs) : r.length≤(frame rs).length := by
  induction rs with
  | nil => simp at h
  | cons x xs ih =>
    rw [frame_cons,size_pair]
    rcases List.mem_cons.mp h with e|yes
    · subst x;omega
    · have q:=ih yes;omega

private theorem flat_bound {A : Type} (l : List A) (f : A→W) (c : Nat)
    (h : ∀a∈l,(f a).length≤c) : (l.flatMap f).length≤l.length*c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (as.length*c)]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun x m=>h x (List.mem_cons_of_mem _ m)))

theorem collect {A : Type} (q : Plan A)
    (z0 : Prints q.base (fun a=>q.field a (q.default a)))
    (call : Computes q.raw (fun s : Σ a,q.Elem a=>q.out s.1 s.2)) :
    Computes (Job.src (p:=q)) (Job.out (p:=q)) := by
  let N := fun (u : Job q)=>u.requests.length+1
  let tr := fun (u : Job q) j=>(u.state j).src
  have tick : Computes (fun p : Σ u,Fin (N u)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply ((step q z0 call).reindex (fun p : Σ u,Fin (N u)=>p.1.state p.2.val)).congr
    intro ⟨u,j⟩
    change (u.state j.val).todo.isEmpty::(u.state j.val).next.src=_
    rw [advance]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change u.requests.drop j.val=[] ↔ _
    rw [List.drop_eq_nil_iff]
    have hj:=j.isLt
    dsimp [N] at *;omega
  obtain ⟨C,d,sz⟩ := call.size_bound
  let price := fun z : Nat=>z+1+z*(C*(4*(z+1))^d)
  have poly : PolyBound price := by
    dsimp [price]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨B,e,cap⟩ := poly
  have seed (u : Job q) : (tr u 0).length=
      2*(q.base u.a).length+1+(2*(frame (u.requests.map (q.field u.a))).length+1) := by
    simp only [tr,Job.state,State.src,List.drop_zero,List.take_zero,List.flatMap_nil,size_pair,List.length_nil,Nat.add_zero]
  have length_ (u : Job q) : u.requests.length≤(frame (u.requests.map (q.field u.a))).length := by
    simpa only [List.length_map] using num (u.requests.map (q.field u.a))
  have run := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (by
      intro u
      have f:=length_ u
      have sb:=seed u
      have h : N u≤(tr u 0).length+1 := by dsimp [N];omega
      exact h.trans ((Nat.le_add_right _ _).trans (cap (tr u 0).length)))
    (by
      intro u j _
      let z := (tr u 0).length
      have eq : z=2*(q.base u.a).length+1+(2*(frame (u.requests.map (q.field u.a))).length+1) := seed u
      have k : (u.requests.take j).length≤z := by
        have f:=length_ u
        have b : (u.requests.take j).length≤u.requests.length := by simp
        omega
      have local_ : ∀x∈u.requests.take j,(q.out u.a x).length≤C*(4*(z+1))^d := by
        intro x hx
        have el := payload_le (u.requests.map (q.field u.a)) _
          (List.mem_map.mpr ⟨x,List.mem_of_mem_take hx,rfl⟩)
        have fit : (q.raw ⟨u.a,x⟩).length+1≤4*(z+1) := by
          simp only [Plan.raw,size_pair];omega
        exact (sz ⟨u.a,x⟩).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _))
      have L := (flat_bound _ _ _ local_).trans (Nat.mul_le_mul_right _ k)
      have rest : (frame ((u.requests.drop j).map (q.field u.a))).length≤
          (frame (u.requests.map (q.field u.a))).length := by
        rw [List.map_drop]
        exact cut _ _
      have p : (tr u j).length≤price z := by
        simp only [tr,Job.state,State.src,size_pair,price];omega
      exact p.trans (cap z)) tick
  have start : Prints (Job.src (p:=q)) (fun u=>tr u 0) :=
    (copy Job.src).first.both ((copy Job.src).second.both (constant Job.src []))
  let finish := copy (fun u=>tr u (N u))
  apply (start.computes.then_ run |>.then_ finish.second.second.computes).congr
  intro u
  dsimp only [tr,Job.state,Job.out]
  rw [List.take_of_length_le (Nat.le_succ _)]

#print axioms collect
#print axioms step
end SharpETH.Compact.NativeBucket.Width.RawMenu