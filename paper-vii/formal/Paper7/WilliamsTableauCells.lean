import Paper7.WilliamsHierarchyOriginal

/-! Each time row records binary head addresses, the finite control and one broadcast
read symbol per tape. Checking an address consults one cell on each tape in the two
successive rows. Agreement at the true head enforces the advertised read symbol. -/
namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape ReductionLanguages
abbrev Cell (width:ℕ):=Fin (2^width)
def pos (radius:ℕ) (j:Cell d):ℤ:=(j.val:ℤ)-radius
theorem pos_inj (radius:ℕ):Function.Injective (pos (d:=d) radius):=by
  intro i j same;apply Fin.ext;unfold pos at same;omega
structure Row (p:Program) (d:ℕ) where
  reg : Fin p.D.q→Bool
  head : Fin p.D.k→Cell d
  tape : Fin p.D.k→Cell d→Fin 2→Bool
  seen : Fin p.D.k→Fin 2→Bool
  pick : Bool
namespace Row
def key (r:Row p d):Query p.D.q p.D.k 2→Bool:=Sum.elim r.reg (fun (j,b)=>r.seen j b)
def act (r:Row p d):Action p.D.q p.D.k 2:=result (p.select r.pick).machine (code r.key)
def reads (r:Row p d) (z:Cell d):Prop:=∀i,r.head i=z→∀b,r.seen i b=r.tape i z b
def agrees (r:Row p d) (R:ℕ) (C:Config p.D.q p.D.k 2):Prop:=
    r.reg=C.register ∧ (∀i,pos R (r.head i)=C.head i) ∧ ∀i z b,r.tape i z b=C.tape i (pos R z) b
def initial (r:Row p d) (R:ℕ) (x:Input) (z:Cell d):Prop:=
    r.reg=p.D.control ∧ (∀i,pos R (r.head i)=0) ∧ ∀i b,r.tape i z b=(p.D.initial x).tape i (pos R z) b
def next (r s:Row p d) (R:ℕ) (z:Cell d):Prop:=
    s.reg=r.act.register ∧ (∀i,pos R (s.head i)=pos R (r.head i)+displacement (r.act.move i)) ∧
    ∀i b,s.tape i z b=if z=r.head i then r.act.write i b else r.tape i z b
def final (r:Row p d):Prop:=p.D.machine.table[code r.key]=none ∧ r.reg p.D.accept=true

theorem key_eq (r:Row p d) (R:ℕ) (C:Config p.D.q p.D.k 2) (state:r.agrees R C)
    (seen:∀z,r.reads z):r.key=read C:=by
  obtain ⟨reg,head,cell⟩:=state;funext key
  rcases key with i|⟨i,b⟩
  · exact congrFun reg i
  · change r.seen i b=C.tape i (C.head i) b;rw [←head i,←cell];exact seen _ i rfl b
theorem start_iff (r:Row p d) (R:ℕ) (x:Input):(∀z,r.initial R x z)↔r.agrees R (p.D.initial x):=by
  constructor
  · intro h;let z:Cell d:=⟨0,Nat.two_pow_pos _⟩
    exact ⟨(h z).1,(h z).2.1,fun i z b=>(h z).2.2 i b⟩
  · rintro ⟨reg,head,data⟩ z;exact ⟨reg,head,fun i b=>data i z b⟩
theorem step_iff (r s:Row p d) (R:ℕ) (C:Config p.D.q p.D.k 2)
    (state:r.agrees R C) (seen:∀z,r.reads z):
    (∀z,r.next s R z)↔s.agrees R (p.advance C r.pick):=by
  have act:r.act=result (p.select r.pick).machine (code (read C)):=congrArg _ (congrArg code (r.key_eq R C state seen))
  let a:=r.act
  have step_:p.advance C r.pick=applyAction a C:=congrArg (fun h=>applyAction h C) act.symm
  rw [step_];obtain ⟨_,head,data⟩:=state
  have eq_ (i) (z:Cell d): (pos R z=C.head i)↔z=r.head i:=by rw [←head i];exact (pos_inj R).eq_iff
  have resp (i) (z:Cell d) (b):(applyAction a C).tape i (pos R z) b=
      (if z=r.head i then r.act.write i b else r.tape i z b):=by
    simp only [applyAction,eq_,data,a]
  constructor
  · intro local_;let z:Cell d:=⟨0,Nat.two_pow_pos _⟩
    refine ⟨(local_ z).1,fun i=>?_,fun i z b=>((local_ z).2.2 i b).trans (resp i z b).symm⟩
    exact ((local_ z).2.1 i).trans (congrArg (·+displacement (a.move i)) (head i))
  · rintro ⟨reg,motion,tape⟩ z
    refine ⟨reg,fun i=>?_,fun i b=>(tape i z b).trans (resp i z b)⟩
    exact (motion i).trans (congrArg (·+displacement (a.move i)) (head i).symm)
theorem end_iff (r:Row p d) (R:ℕ) (C:Config p.D.q p.D.k 2) (state:r.agrees R C)
    (seen:∀z,r.reads z):r.final↔p.halt C ∧ C.register p.D.accept=true:=by
  unfold final;exact and_congr (iff_of_eq (congrArg (fun v=>p.D.machine.table[code v]=none) (r.key_eq R C state seen))) (iff_of_eq (congrArg (fun f=>f p.D.accept=true) state.1))
end Row
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.Row.step_iff
#print axioms Paper7.WilliamsTableau.Row.end_iff
