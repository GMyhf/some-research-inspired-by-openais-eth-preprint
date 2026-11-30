import Paper7.AlgebraClauseHost
import Paper7.FinitePrecisionModeLabels
import Mathlib.Logic.Equiv.Fintype

/-! Full-size physical packet geometry. An ordered base pair indexes
one orientation of its unordered template, independently of the slot.
A fixed ordered class has one slot of each number for every packet copy. -/

namespace Paper7.SourceSeats

open ModeLabels
attribute [local instance] Classical.propDecidable

abbrev Word (a r:ℕ) := Fin a→Fin r
abbrev Cell (a r:ℕ) := Word a r × Word a r
abbrev Copies (b:ℕ) := Fin b × Fin 4
abbrev Page (a r b:ℕ) := Cell a r × Copies b
abbrev Slot (a:ℕ) := Fin (2^a)
abbrev Seat (a r b:ℕ) := Page a r b × Slot a

def turn {a r:ℕ} (x:Slot a) (c:Cell a r) : Cell a r :=
  (fun i=>if digit i.val x.val then c.2 i else c.1 i,
   fun i=>if digit i.val x.val then c.1 i else c.2 i)

theorem turn_turn {a r:ℕ} (x:Slot a) (c:Cell a r) : turn x (turn x c)=c := by
  apply Prod.ext <;> funext i <;> by_cases h:digit i.val x.val=true <;> simp [turn,h]

def cell {a r b:ℕ} (z:Seat a r b) := turn z.2 z.1.1

def chart (a r b:ℕ) : Seat a r b ≃ Cell a r × (Copies b × Slot a) where
  toFun z:=(cell z,z.1.2,z.2)
  invFun z:=((turn z.2.2 z.1,z.2.1),z.2.2)
  left_inv z:=by rcases z with ⟨⟨c,j⟩,s⟩;simp [cell,turn_turn]
  right_inv z:=by rcases z with ⟨c,j,s⟩;simp [cell,turn_turn]

theorem class_size {a r b:ℕ} (c:Cell a r) :
    Fintype.card {z:Seat a r b //cell z=c}=b*4*2^a := by
  let e : {z:Seat a r b //cell z=c} ≃ Copies b×Slot a := {
    toFun :=fun z=>((chart a r b) z.val).2
    invFun :=fun z=>⟨(chart a r b).symm (c,z),congrArg Prod.fst ((chart a r b).apply_symm_apply (c,z))⟩
    left_inv :=by intro z;apply Subtype.ext;apply (chart a r b).injective;rw [Equiv.apply_symm_apply];exact Prod.ext z.property.symm rfl
    right_inv :=fun z=>congrArg Prod.snd ((chart a r b).apply_symm_apply (c,z)) }
  rw [Fintype.card_congr e]
  simp

def extreme (a:ℕ) (b:Bool) : Slot a :=
  if b then ⟨2^a-1,by have:=Nat.two_pow_pos a;omega⟩ else ⟨0,Nat.two_pow_pos a⟩

theorem extreme_injective {a:ℕ} (ha:0<a) : Function.Injective (extreme a) := by
  have hh : 1<2^a := Nat.one_lt_two_pow ha.ne'
  intro x y h
  have he:=congrArg Fin.val h
  cases x <;> cases y <;> try rfl
  · change 0=2^a-1 at he;omega
  · change 2^a-1=0 at he;omega

def marked {a r b:ℕ} (c:Cell a r) (k:Fin b×Bool) : Seat a r b :=
  (chart a r b).symm (c,⟨k.1,0⟩,extreme a k.2)

theorem marked_cell {a r b:ℕ} (c:Cell a r) (k:Fin b×Bool) : cell (marked c k)=c :=
  congrArg Prod.fst ((chart a r b).apply_symm_apply _)

theorem marked_injective {a r b:ℕ} (ha:0<a) (c:Cell a r) : Function.Injective (marked (b:=b) c) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have h:=(chart a r b).symm.injective e
  exact Prod.ext (congrArg (fun v:Cell a r×(Copies b×Slot a)=>v.2.1.1) h)
    (extreme_injective ha (congrArg (fun v:Cell a r×(Copies b×Slot a)=>v.2.2) h))

theorem quarter_boundary {a r b:ℕ} (c:Cell a r) (k:Fin b) (e:Bool) :
    marked (cell ((c,(k,0)),extreme a e)) (k,e)=((c,(k,0)),extreme a e) :=
  (chart a r b).symm_apply_apply _

/-- Any pair of injections prescribing corresponding marked seats can
be extended to a bijection of all physical wires when the class sizes
agree. The statement gives the action on every prescribed element. -/
noncomputable def complete {X Y I:Type} [Fintype X] [Fintype Y]
    (e:X≃Y) (s:I↪X) (w:I↪Y) : X≃Y := by
  classical
  let t : I↪Y:=s.trans e.toEmbedding
  let eq : Set.range t ≃ Set.range w := (Equiv.ofInjective t t.injective).symm.trans (Equiv.ofInjective w w.injective)
  exact e.trans eq.extendSubtype

theorem prescribed {X Y I:Type} [Fintype X] [Fintype Y]
    (e:X≃Y) (s:I↪X) (w:I↪Y) (i:I) : complete e s w (s i)=w i := by
  classical
  let t:=s.trans e.toEmbedding
  let h : Set.range t ≃ Set.range w := (Equiv.ofInjective t t.injective).symm.trans (Equiv.ofInjective w w.injective)
  change h.extendSubtype (t i)=_
  rw [Equiv.extendSubtype_apply_of_mem h _ (Set.mem_range_self _)]
  change w ((Equiv.ofInjective t t.injective).symm ⟨t i,_⟩)=w i
  exact congrArg w ((Equiv.ofInjective t t.injective).symm_apply_apply i)

#print axioms class_size
#print axioms marked_injective
#print axioms quarter_boundary
#print axioms prescribed

end Paper7.SourceSeats
