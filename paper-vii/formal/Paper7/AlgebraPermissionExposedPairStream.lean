import Paper7.AlgebraPermissionExposedProtectedFrame
import Paper7.CircuitLanguageFamilyFileTransducer

/-! The standard physical guarded writer emits exactly the values of
present pairs, in ascending byte order. It inspects every activity
bit and returns genuine zero output bits as occupied symbols. -/
namespace Paper7.PermissionExposedPairStream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation
abbrev Pair_:=Bool×Bool
def raw (p:List Pair_):List Bool:=p.flatMap fun c=>[c.1,c.2]
def selected (p:List Pair_):List Bool:=p.flatMap fun c=>if c.1 then [c.2] else []
def sites (a n:ℕ):=(List.range n).map fun j=>(a+2*j,a+2*j+1)
theorem raw_length (p:List Pair_):(raw p).length=2*p.length:=by
  induction p with | nil=>rfl | cons x p ih=>change (raw p).length+1+1=2*(p.length+1);rw [ih];omega
theorem next (a n:ℕ):sites a (n+1)=(a,a+1)::sites (a+2) n:=by
  simp only [sites,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,Nat.add_zero]
  apply congrArg (List.cons _);apply List.map_congr_left;intro i _
  change (a+2*(i+1),a+2*(i+1)+1)=(a+2+2*i,a+2+2*i+1);congr 1 <;> omega

theorem printed (m:ℤ→Bool) (a:ℕ) (p:List Pair_) (window:view m a (raw p).length=raw p):
    Guarded.fields m 0 (sites a p.length)=selected p:=by
  induction p generalizing a with
  | nil=>rfl
  | cons c p ih=>
    change view m a ([c.1,c.2]++raw p).length=[c.1,c.2]++raw p at window
    obtain ⟨head,tail_⟩:=view_split m a [c.1,c.2] (raw p) window
    change m a::m (a+1:ℕ)::[]=[c.1,c.2] at head
    have active:m a=c.1:=List.cons.inj head |>.1
    have value_:m (a+1:ℕ)=c.2:=List.cons.inj (List.cons.inj head).2 |>.1
    change Guarded.fields m 0 (sites a (p.length+1))=_
    rw [next,Guarded.fields]
    simp only [Int.zero_add,active,selected,List.flatMap_cons]
    rw [ih (a+2) tail_];cases c.1
    · rfl
    · change m (↑a+1)::selected p=c.2::selected p;exact congrArg (·::selected p) value_

theorem zeros (n:ℕ):raw (List.replicate n (false,false))=List.replicate (2*n) false:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ];change false::false::raw _=_
    rw [ih,show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ]

theorem empty_ (n:ℕ):selected (List.replicate n (false,false))=[]:=by
  induction n with | zero=>rfl | succ n ih=>rw [List.replicate_succ];exact ih

#print axioms printed
end Paper7.PermissionExposedPairStream
