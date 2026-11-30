import Paper7.NativeBarrierHardPinUnit

namespace Paper7.NativeHardPins
open CircuitEncoding SharedCircuit DefinitionalCNF

def shorten [DecidableEq V]:Clause V→Option (Clause V)
  | [a,b,y]=>if a.1=b.1 then if a.2=b.2 then some [a,y] else none else some [a,b,y]
  | q=>some q

def tidy [DecidableEq I]:Op I n→Op I n
  | .binary f a b=>if a=b then .unary (fun x=>f x x) a else .binary f a b
  | g=>g

theorem lift_inj:Function.Injective (lift:Wire I n→Wire I (n+1)):=by
  intro a b h;cases a <;>cases b <;>simp [lift] at h ⊢ <;>assumption

theorem compact_clauses [DecidableEq I] (g:Op I n):(clauses g).filterMap shorten=clauses (tidy g):=by
  cases g with
  | constant b=>rfl
  | unary f a=>rfl
  | binary f a b=>
    by_cases same:a=b
    · subst b;simp [tidy,clauses,shorten]
    · have diff:lift a≠lift b:=fun h=>same (lift_inj h)
      simp [tidy,clauses,shorten,same,diff]

theorem tidy_value [DecidableEq I] (g:Op I n) (v:Wire I n→Bool):(tidy g).apply v=g.apply v:=by
  cases g with
  | constant b=>rfl
  | unary f a=>rfl
  | binary f a b=>by_cases h:a=b <;>simp [tidy,h,Op.apply]

def clean [DecidableEq I]:{n:ℕ}→Program (Op I) n→Program (Op I) n
  | _,.empty=>.empty
  | _,.push p g=>.push (clean p) (tidy g)
theorem clean_run [DecidableEq I] (p:Program (Op I) n) (x:I→Bool):(clean p).run (Op.value x)=p.run (Op.value x):=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [clean,Program.run,ih,Op.value,tidy_value]

def cleaned [DecidableEq I] (c:Circuit I):Circuit I:=⟨c.gates,clean c.table,c.output⟩
theorem clean_eval [DecidableEq I] (c:Circuit I) (x:I→Bool):(cleaned c).eval x=c.eval x:=by change Sum.elim x ((clean c.table).run (Op.value x)) c.output=_;rw [clean_run];rfl

theorem proper [DecidableEq I] (g:Op I n):∀C∈clauses (tidy g),(C.map Prod.fst).Nodup:=by
  have fresh (a:Wire I n):lift a≠.inr 0:=by cases a <;>simp [lift]
  cases g with
  | constant b=>simp [tidy,clauses]
  | unary f a=>simp [tidy,clauses,fresh]
  | binary f a b=>
    by_cases same:a=b
    · subst b;simp [tidy,clauses,fresh]
    · have d:lift a≠lift b:=fun h=>same (lift_inj h)
      simp [tidy,clauses,same,fresh,d]

theorem clean_proper [DecidableEq I] (p:Program (Op I) n):∀C∈base (clean p),(C.map Prod.fst).Nodup:=by
  induction p with
  | empty=>simp [clean,base]
  | push p g ih=>
    intro C h
    rcases List.mem_append.mp h with prev|now
    · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp prev
      change ((t.map (fun l=>(lift l.1,l.2))).map Prod.fst).Nodup
      have m:((t.map (fun l=>(lift l.1,l.2))).map Prod.fst)=(t.map Prod.fst).map lift:=by simp only [List.map_map];rfl
      rw [m];exact (ih t ht).map lift_inj
    · exact proper g C now

end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.compact_clauses
#print axioms Paper7.NativeHardPins.clean_proper

