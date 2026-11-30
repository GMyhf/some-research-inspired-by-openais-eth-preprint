import Paper7.FinitePrecisionEliminationStep

/-! Complete variable elimination on supplied scopes, including
tabulation of the original circuits at all local Boolean inputs and
the complementary output literals. All carried tables are shared. -/

namespace Paper7.FactorElimination

open Finset TreeDescent FiniteArithmetic HomogeneousCompilation BooleanSection
open scoped BigOperators

variable {R S I:Type} [CommRing R] [CommRing S] {m:ℕ}

noncomputable def finish (s:Scopes 0) : Expr R (State s) :=
  finiteProd fun f:s.Label=>.atom (.inl (.inr ⟨f,fun _=>false⟩))

noncomputable def sweep : {m:ℕ}→(s:Scopes m)→Circuit R (State s) Unit
  | 0,s=>(finish s).compile
  | _+1,s=>.seq (step s) (sweep (next s))

theorem sweep_value (φ:R→+*S) : {m:ℕ}→(s:Scopes m)→(w:Fin m×Bool→S)→(T:Port s→S)→
    (sweep (R:=R) s).evalMap φ (Sum.elim w T) ()=weighted s w T
  | 0,s,w,T=>by
    rw [sweep,expr_compile,finish,finiteProd_map]
    unfold weighted
    rw [Fintype.sum_unique]
    simp only [Fin.prod_univ_zero,one_mul,Expr.evalMap,Wire.evalMap,Sum.elim_inl,Sum.elim_inr,tableProduct]
    apply prod_congr rfl;intro f _
    apply congrArg (fun z=>T ⟨f,z⟩)
    exact funext fun j=>j.val.elim0
  | _+1,s,w,T=>by
    rw [sweep,Circuit.evalMap,step_value,sweep_value,step_sum]

theorem sweep_budget : {m:ℕ}→(s:Scopes m)→(w:ℕ)→width s≤w→
    (sweep (R:=R) s).gates≤2^(w+1)*(3*m+Fintype.card s.Label)
  | 0,s,w,_=>by
    simp only [sweep,Expr.compile_ops,finish,finiteProd_ops,Expr.ops,sum_const_zero,zero_add,
      Nat.mul_zero]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  | m+1,s,w,hw=>by
    have hb:(bag s).card≤w:=(le_max_left _ _).trans hw
    have hn:width (next s)≤w:=(le_max_right _ _).trans hw
    have charge : (step (R:=R) s).gates≤2^(w+1)*(Fintype.card (Hit s)+2) := by
      rw [step_cost,pow_succ]
      have p := Nat.pow_le_pow_right (show 0<2 by decide) hb
      calc
        _≤2^w*(2*Fintype.card (Hit s)+3) := Nat.mul_le_mul_right _ p
        _≤_ := by nlinarith [Nat.zero_le (2^w)]
    have recurse:= sweep_budget (next s) w hn
    have drop:=consumed s
    rw [sweep,Circuit.gates]
    calc
      _≤2^(w+1)*(Fintype.card (Hit s)+2)+2^(w+1)*(3*m+Fintype.card (next s).Label) := Nat.add_le_add charge recurse
      _=_ := by rw [←Nat.mul_add];congr 1;omega

abbrev Factor (R I:Type) {m:ℕ} (s:Scopes m) := (f:s.Label)→Circuit R (I ⊕ ↥(s.vars f)) Unit

def tabulateOne (s:Scopes m) (F:Factor R I s) (u:Port s) : Circuit R (I ⊕ Fin m) Unit :=
  .seq (.wiring (Sum.elim (fun i=>.inl (.inl i)) (fun z=>.inr (bitValue (u.2 z)))))
    (F u.1)

noncomputable def tabulate (s:Scopes m) (F:Factor R I s) : Circuit R (I ⊕ Fin m) (Port s) :=
  .seq (.bundle (fun i:Fin (Fintype.card (Port s))=>tabulateOne s F ((Fintype.equivFin (Port s)).symm i)))
    (.wiring fun u=>.inl (Fintype.equivFin (Port s) u))

noncomputable def compile (s:Scopes m) (F:Factor R I s) : Circuit R (I ⊕ Fin m) Unit :=
  .seq (.par (.seq (.wiring (fun i=>.inl (.inr i))) (ColorPrefix.complements m)) (tabulate s F)) (sweep s)

def getTable (φ:R→+*S) (s:Scopes m) (F:Factor R I s) (x:I→S) (u:Port s) : S :=
  (F u.1).evalMap φ (Sum.elim x (fun j=>bitValue (u.2 j))) ()

theorem tabulate_value (φ:R→+*S) (s:Scopes m) (F:Factor R I s) (x:I→S) (y:Fin m→S) (u:Port s) :
    (tabulate s F).evalMap φ (Sum.elim x y) u=getTable φ s F x u := by
  change (tabulateOne s F ((Fintype.equivFin (Port s)).symm ((Fintype.equivFin (Port s)) u))).evalMap φ (Sum.elim x y) ()=_
  rw [Equiv.symm_apply_apply]
  simp only [tabulateOne,Circuit.evalMap,getTable]
  apply congrArg (fun v=>(F u.1).evalMap φ v ())
  funext i
  rcases i with i|j
  · rfl
  · cases e:u.2 j <;> simp [bitValue,e,Wire.evalMap]

theorem compile_value (φ:R→+*S) (s:Scopes m) (F:Factor R I s) (x:I→S) (y:Fin m→S) :
    (compile s F).evalMap φ (Sum.elim x y) ()=
      ∑z:Fin m→Bool,(∏i,if z i then y i else 1-y i)*∏f:s.Label,
        (F f).evalMap φ (Sum.elim x (fun j=>bitValue (z j.val))) () := by
  let marks (u:Fin m×Bool):=if u.2 then y u.1 else 1-y u.1
  have c : (ColorPrefix.complements (R:=R) m).evalMap φ y=marks := by
    funext u
    rw [ColorPrefix.complements,ColorPrefix.collect_map]
    cases e:u.2 <;> simp [e,marks,Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]
  have tables:=funext (tabulate_value φ s F x y)
  change (sweep s).evalMap φ (Sum.elim ((ColorPrefix.complements m).evalMap φ y)
    ((tabulate s F).evalMap φ (Sum.elim x y))) ()=_
  rw [c,tables,sweep_value]
  rfl

theorem tabulate_cost (s:Scopes m) (F:Factor R I s) :
    (tabulate s F).gates=∑f,2^(s.vars f).card*(F f).gates := by
  simp only [tabulate,Circuit.gates,add_zero,tabulateOne,zero_add]
  rw [(Fintype.equivFin (Port s)).symm.sum_comp (fun u=>(F u.1).gates),Fintype.sum_sigma]
  simp

theorem compile_cost (s:Scopes m) (F:Factor R I s) :
    (compile s F).gates≤2^(width s+1)*((∑f,(F f).gates)+Fintype.card s.Label+5*m) := by
  let M:=2^(width s+1)
  have p:0<M:=by dsimp [M];positivity
  have tt:(tabulate s F).gates≤M*∑f,(F f).gates := by
    rw [tabulate_cost,mul_sum]
    exact sum_le_sum fun f _=>Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (original_scope s f))
  have hh:=sweep_budget (R:=R) s (width s) le_rfl
  have cc:=ColorPrefix.complements_cost (R:=R) m
  change (0+(ColorPrefix.complements (R:=R) m).gates+(tabulate s F).gates)+(sweep s).gates≤_
  rw [cc,zero_add]
  calc
    _≤M*(2*m)+M*(∑f,(F f).gates)+M*(3*m+Fintype.card s.Label) :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ p) tt) hh
    _=_ := by dsimp [M];ring

#print axioms sweep_value
#print axioms compile_value
#print axioms compile_cost

end Paper7.FactorElimination
