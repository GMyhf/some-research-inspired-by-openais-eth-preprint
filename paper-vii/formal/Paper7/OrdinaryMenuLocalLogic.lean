import Paper7.OrdinaryMenuGenuineTarget
import Paper7.OrdinaryMenuWireSigns
import Paper7.CNFPortNetwork
import Paper7.OrdinaryMenuSlotSpins

/-! On the same half-edges, each original variable has two possible
constant assignments, including the isolated-variable case; an original
clause checks its own literal signs; a signed unit checks its one forced
end. The right table compares exactly its two ports. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerHost
open CNFCloning CNFPortNetwork NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original
open scoped Classical BigOperators
def kind(q:Layout):q.graph.V→Kind
  | .inl (.inl (.inl _)) => .copy
  | .inl (.inl (.inr _)) => .clause
  | .inl (.inr (_,b)) => if b then .clause else .free
  | .inr (_,b) => if b then .clause else .free
abbrev sign(q:Layout):q.graph.E→Bool:=WireSigns.bit q
def all_(q:Layout)(v:q.graph.V)(y:q.graph.E→Bool)(b:Bool):Prop:=∀e,q.graph.left e=v→y e=b
def satisfied(q:Layout)(v:q.graph.V)(y:q.graph.E→Bool):Prop:=∃e,q.graph.left e=v ∧ y e=q.sign e
def localValue(q:Layout)(v:q.graph.V)(y:q.graph.E→Bool):ℕ:=
  match q.kind v with
  | .copy => (if q.all_ v y false then 1 else 0)+(if q.all_ v y true then 1 else 0)
  | .clause => if q.satisfied v y then 1 else 0
  | .free => 1
def yes(q:Layout)(e:Position q.p.F)(y:q.graph.E→Bool):Prop:=
  y (.inl (.inl (e,true)))=q.p.F[e.1][e.2].2
theorem all_variable(q:Layout)(j:Fin q.p.n)(y:q.graph.E→Bool)(b:Bool):
    q.all_ (.inl (.inl (.inl j))) y b ↔
      ∀e:PortPolynomial.Port (owner q.p.F) j,y (.inl (.inl (e.val,false)))=b:=by
  constructor
  · intro h e;exact h _ (congrArg (fun z=>Sum.inl (Sum.inl (Sum.inl z))) e.property)
  · rintro h ((⟨e,t⟩|v)|u) eq_
    · cases t with
      |true=>exact False.elim (Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj eq_)))
      |false=>
        have same:owner q.p.F e=j:=by exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq_))
        exact h ⟨e,same⟩
    · exact False.elim (Sum.inr_ne_inl (Sum.inl.inj eq_))
    · exact False.elim (Sum.inr_ne_inl eq_)
theorem sat_clause(q:Layout)(j:Fin q.p.m)(y:q.graph.E→Bool):
    q.satisfied (.inl (.inl (.inr j))) y ↔ ∃i:Fin (q.p.F[j].length),q.yes ⟨j,i⟩ y:=by
  constructor
  · rintro ⟨((⟨⟨k,i⟩,b⟩|v)|u),same,h⟩
    · cases b with
      |false=>exact False.elim (Sum.inl_ne_inr (Sum.inl.inj (Sum.inl.inj same)))
      |true=>
        have k_:k=j:=by exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj same))
        subst k;exact ⟨i,h⟩
    · exact False.elim (Sum.inr_ne_inl (Sum.inl.inj same))
    · exact False.elim (Sum.inr_ne_inl same)
  · rintro ⟨i,h⟩;exact ⟨.inl (.inl (⟨j,i⟩,true)),rfl,h⟩
theorem one_baseline(q:Layout)(v:_)(b:Bool)(y:q.graph.E→Bool):
    q.satisfied (.inl (.inr (v,b))) y ↔ y (.inl (.inr (v,b)))=true:=by
  constructor
  · rintro ⟨((e|u)|w),same,h⟩
    · exact False.elim (Sum.inl_ne_inr (Sum.inl.inj same))
    · have s:u=(v,b):=Sum.inr.inj (Sum.inl.inj same)
      subst u;exact h
    · exact False.elim (Sum.inr_ne_inl same)
  · intro h;exact ⟨.inl (.inr (v,b)),rfl,h⟩
theorem one_marker(q:Layout)(v:_)(b:Bool)(y:q.graph.E→Bool):
    q.satisfied (.inr (v,b)) y ↔ y (.inr (v,b))=MarkerHost.polarity v:=by
  constructor
  · rintro ⟨(e|u),same,h⟩
    · exact False.elim (Sum.inl_ne_inr same)
    · have s:u=(v,b):=Sum.inr.inj same
      subst u;exact h
  · intro h;exact ⟨.inr (v,b),rfl,h⟩
theorem literal_or(q:Layout)(j:Fin q.p.m)(y:q.graph.E→Bool):
    (List.ofFn (fun i:Fin (q.p.F[j].length)=>if q.p.F[j][i].2 then y (.inl (.inl (⟨j,i⟩,true))) else
      !(y (.inl (.inl (⟨j,i⟩,true)))))).any id=true ↔ ∃i:Fin (q.p.F[j].length),q.yes ⟨j,i⟩ y:=by
  simp only [List.any_eq_true,List.mem_ofFn,id_eq]
  constructor
  · rintro ⟨b,⟨i,rfl⟩,h⟩;refine ⟨i,?_⟩
    change y (.inl (.inl (⟨j,i⟩,true)))=q.p.F[j][i].2
    cases hs:q.p.F[j][i].2 <;>cases hy:y (.inl (.inl (⟨j,i⟩,true))) <;>simp_all
  · rintro ⟨i,h⟩;refine ⟨_,⟨i,rfl⟩,?_⟩
    change y (.inl (.inl (⟨j,i⟩,true)))=q.p.F[j][i].2 at h
    rw [h];cases q.p.F[j][i].2 <;>rfl
private theorem cast_indicator {A:Type} [Semiring A] (p:Prop) (d e:Decidable p):
    @ite A p d 1 0 = ((@ite ℕ p e 1 0 : ℕ):A):=by
  by_cases h:p
  · simp only [if_pos h,Nat.cast_one]
  · simp only [if_neg h,Nat.cast_zero]

theorem left_value(n:Native)(v:n.l.graph.V)(y:n.l.graph.E→Bool):
    n.q.N.lval v y=(n.l.localValue v y:Integral n.d.s n.d.ell):=by
  rcases v with (((j|c)|⟨u,b⟩)|⟨u,b⟩)
  · change WireCopies.table (owner n.l.p.F) (fun _ _=>(1:Integral n.d.s n.d.ell)) j
      (fun e=>y (.inl (.inl (e.val,false))))=(((if n.l.all_ _ y false then 1 else 0)+(if n.l.all_ _ y true then 1 else 0):ℕ):_)
    rw [all_variable,all_variable];simp only [WireCopies.table,Fintype.sum_bool,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero];ac_rfl
  · change (if (List.ofFn (fun i:Fin (n.l.p.F[c].length)=>if n.l.p.F[c][i].2 then
        y (.inl (.inl (⟨c,i⟩,true))) else !(y (.inl (.inl (⟨c,i⟩,true)))))).any id
        then (1:Integral n.d.s n.d.ell) else 0)=
      ((if n.l.satisfied (.inl (.inl (.inr c))) y then 1 else 0:ℕ):Integral n.d.s n.d.ell)
    rw [sat_clause,←literal_or]
    exact cast_indicator (A:=Integral n.d.s n.d.ell) _ _ _
  · cases b with
    |false=>
      change (1:Integral n.d.s n.d.ell)=((1:ℕ):Integral n.d.s n.d.ell)
      exact Nat.cast_one.symm
    |true=>
      change (if y (.inl (.inr (u,true))) then (1:Integral n.d.s n.d.ell) else 0)=
        ((if n.l.satisfied (.inl (.inr (u,true))) y then 1 else 0:ℕ):Integral n.d.s n.d.ell)
      rw [one_baseline]
      exact cast_indicator (A:=Integral n.d.s n.d.ell) _ _ _
  · cases b with
    |false=>
      change (1:Integral n.d.s n.d.ell)=((1:ℕ):Integral n.d.s n.d.ell)
      exact Nat.cast_one.symm
    |true=>
      change (if y (.inr (u,true))=MarkerHost.polarity u then (1:Integral n.d.s n.d.ell) else 0)=
        ((if n.l.satisfied (.inr (u,true)) y then 1 else 0:ℕ):Integral n.d.s n.d.ell)
      rw [one_marker]
      exact cast_indicator (A:=Integral n.d.s n.d.ell) _ _ _
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.left_value
