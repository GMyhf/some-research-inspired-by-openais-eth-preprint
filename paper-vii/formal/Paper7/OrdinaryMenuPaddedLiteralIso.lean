import Paper7.OrdinaryMenuPaddedLiteralFactors

/-! The chronological padded CNF and the typed marker network have an
isomorphism on each individual half-wire, both endpoints, and both
tensor tables. Old row and within-clause names are preserved exactly. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF OrdinaryMenuThreshold CNFCloning OrdinaryPermissions SourceFormula SourceSeats
open NativeNetwork SourceHost NativeRename
open scoped Classical BigOperators
variable {X R : Type} [Fintype X] [CommRing R] {k a r h : ℕ} (S : CNF X) (sg : Fin k→Bool)
local notation "H" => host S sg

def ends (K : Type) : K×Bool ≃ K⊕K where
  toFun b:=if b.2 then .inr b.1 else .inl b.1
  invFun:=Sum.elim (fun j=>(j,false)) (fun j=>(j,true))
  left_inv:=by rintro ⟨j,b⟩;cases b <;>rfl
  right_inv:=by intro j;cases j <;>rfl
def rowNames : Nodes S⊕(Fin k×Bool) ≃ Nodes H :=
  ((Equiv.refl (Nodes S)).sumCongr (ends (Fin k))).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.refl _).sumCongr (clauses S sg)))
def halfWires : ((Position S×Bool)⊕(Fin k×Bool)) ≃ Position H×Bool :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((positions S sg).prodCongr (Equiv.refl Bool))

omit [CommRing R] in
private theorem alternatives {p q : Prop} [Decidable p] [Decidable q] (eq_ : p↔q) (one zero : R) :
    (if p then one else zero)=if q then one else zero := by
  by_cases live : q
  · rw [if_pos (eq_.mpr live),if_pos live]
  · rw [if_neg (mt eq_.mp live),if_neg live]

variable (z : FixedClause.Signs S)
set_option maxHeartbeats 850000 in
def ordinary : Iso (disjoint (valued (R:=R) S z) (MarkerHost.signed R sg))
    (valued H (extend S sg z)) where
  edges := halfWires S sg
  rows := rowNames S sg
  cols := positions S sg
  left w := by
    rcases w with ⟨p,b⟩|⟨j,b⟩
    · cases b
      · exact congrArg Sum.inl (owner_old S sg p)
      · rfl
    · cases b
      · exact congrArg Sum.inl (owner_new S sg j)
      · rfl
  right w := by rcases w with ⟨p,b⟩|⟨j,b⟩ <;>rfl
  rowEval v x := by
    rcases v with (v|c)|⟨j,b⟩
    · change (valued H _).lval (.inl (.inl v)) x =
        (valued S z).lval (.inl v) (fun e=>x (occurrence S sg e.1,e.2))
      rw [variable_form,variable_form]
      apply Finset.sum_congr rfl
      intro b _
      by_cases live : ∀p:Position S,owner S p=v→x (occurrence S sg p,false)=b
      · rw [if_pos ((test_old S sg x v b).mpr live),if_pos live]
      · rw [if_neg (mt (test_old S sg x v b).mp live),if_neg live]
    · change (valued H _).lval (.inr (clause S sg c)) x =
        (valued S z).lval (.inr c) (fun e=>x (occurrence S sg e.1,e.2))
      rw [clause_form,clause_form]
      exact alternatives (test_clause S sg z x c) (1:R) 0
    · cases b
      · change (valued H _).lval (.inl (.inr j)) x=1
        simp only [variable_form,test_new,Fintype.sum_bool]
        cases x (singleton S sg j,false) <;>simp
      · change (valued H _).lval (.inr (appended S sg j)) x =
          if x (singleton S sg j,true)=sg j then 1 else 0
        rw [clause_form]
        exact alternatives (test_singleton S sg z x j) (1:R) 0
  colEval v x := by cases v <;>rfl

private def reverse {N C : Net R} (e : Iso N C) : Iso C N where
  edges:=e.edges.symm
  rows:=e.rows.symm
  cols:=e.cols.symm
  left w:=by
    apply e.rows.injective
    rw [←e.left,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  right w:=by
    apply e.cols.injective
    rw [←e.right,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rowEval v x:=by
    have law:=e.rowEval (e.rows.symm v) (x∘e.edges.symm)
    simpa only [Equiv.apply_symm_apply,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using law.symm
  colEval v x:=by
    have law:=e.colEval (e.cols.symm v) (x∘e.edges.symm)
    simpa only [Equiv.apply_symm_apply,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using law.symm

private def compose {N C D : Net R} (f : Iso N C) (g : Iso C D) : Iso N D where
  edges:=f.edges.trans g.edges
  rows:=f.rows.trans g.rows
  cols:=f.cols.trans g.cols
  left w:=by rw [Equiv.trans_apply,g.left,f.left,Equiv.trans_apply]
  right w:=by rw [Equiv.trans_apply,g.right,f.right,Equiv.trans_apply]
  rowEval v x:=by rw [Equiv.trans_apply,g.rowEval,f.rowEval];rfl
  colEval v x:=by rw [Equiv.trans_apply,g.colEval,f.colEval];rfl

variable (l : Nodes S→Word a r) (c : Position S→Word a r)
  (nm : Fin k≃Additional (h:=h) S l c)
local notation "pol" => fixed S l c nm
def marked : Iso (OrdinaryMenu.graph (h:=h) (sideOwner S) l c
    (fun v x=>MvPolynomial.eval (fun i=>(NativeSigns.raw S i z:R)) (NativeSigns.tables S v x)))
    (valued (host S pol) (extend S pol z)) :=
  compose (reverse (sameSigns nm (valued S z) MarkerHost.polarity)) (ordinary S pol z)

theorem marked_old_wire (p : Position S) (b : Bool) :
    (marked (R:=R) S z l c nm).edges (.inl (.inl (p,b)))=(occurrence S pol p,b) := by
  change halfWires S pol ((endpoints nm (Position S×Bool)).symm (.inl (.inl (p,b))))=_
  rw [show (endpoints nm (Position S×Bool)).symm (.inl (.inl (p,b)))=.inl (p,b) from
    (endpoints nm _).symm_apply_eq.mpr rfl]
  rfl

theorem marked_old_clause (i : Fin S.length) :
    (marked (R:=R) S z l c nm).rows (.inl (.inl (.inr i)))=.inr (clause S pol i) := by
  change rowNames S pol ((endpoints nm (Nodes S)).symm (.inl (.inl (.inr i))))=_
  rw [show (endpoints nm (Nodes S)).symm (.inl (.inl (.inr i)))=.inl (.inr i) from
    (endpoints nm _).symm_apply_eq.mpr rfl]
  rfl

end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.ordinary
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.marked
