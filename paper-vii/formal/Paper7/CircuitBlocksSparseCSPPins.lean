import Paper7.CircuitBlocksSparseCSPSource
import Paper7.CircuitBlocksDeployedDegree

/-! The actual subdivided graph has only one receiving pin per distinct variable
and predicate. Its number of pins and edges is bounded by the raw occurrence count. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open SharedCircuit TruthCNF Placed Boundary Boundary.Source Boundary.Deployment

abbrev Shape.UsedName (x : Shape) := {i : Fin x.w // x.Used i}
abbrev Shape.Port (x : Shape) := (placement x.owners x.program).Port
abbrev Shape.tree (x : Shape) := chain x.owners x.program

def Shape.port (x : Shape) : x.UsedName ≃ x.Port where
  toFun i := .inl ⟨i.val,(used_input x i.val).mpr i.property⟩
  invFun
    | .inl i => ⟨i.val,(used_input x i.val).mp i.property⟩
    | .inr j => (no_gate x j.val j.property).elim
  left_inv _ := rfl
  right_inv q := by cases q with | inl _ => rfl | inr j => exact (no_gate x j.val j.property).elim

theorem on_port (x : Shape) (i : x.UsedName) (b : Fin x.b) :
    pinned x.owners x.program (addr (.inl i.val : Signal x.w x.g)) b.val=true ↔
      x.variableBlock i.val=b ∨ ∃ j, x.Hits i.val j ∧ x.predicateBlock j=b := by
  rw [pin_correct, (used_input x i.val).mpr i.property,Bool.true_and,Bool.or_eq_true,
    decide_eq_true_eq, read_input]
  rfl

theorem predicate_injective (x : Shape) : Function.Injective x.predicateBlock :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin x.b => j.val) h)
theorem variable_injective (x : Shape) : Function.Injective x.variableBlock := by
  intro i j h
  have eq := congrArg Fin.val h
  change x.v+i.val=x.v+j.val at eq
  exact Fin.ext (Nat.add_left_cancel eq)

theorem signals (x : Shape) (i : x.UsedName) : signal x.owners x.program (x.port i)=.inl i.val := rfl

def Shape.pairAt (x : Shape) (u : Fin x.I ⊕ Fin x.I) : Signal x.w x.g × Fin x.b :=
  Sum.elim (fun r => (.inl (x.name r),x.variableBlock (x.name r)))
    (fun r => (.inl (x.name r),x.predicateBlock (x.predicate r))) u

theorem covers (x : Shape) (p : x.tree.Pin) : ∃ u, x.pairAt u=(asPair x.owners x.program p).val := by
  rcases p with ⟨s,k⟩
  obtain ⟨i,rfl⟩ := x.port.surjective s
  let p : x.tree.Pin := ⟨x.port i,k⟩
  let b := x.tree.block p
  have on_ := (asPair x.owners x.program p).property
  change pinned x.owners x.program (addr (.inl i.val : Signal x.w x.g)) b.val=true at on_
  change ∃ u,x.pairAt u=(.inl i.val,b)
  rcases (on_port x i b).mp on_ with home|⟨j,⟨r,hn,hj⟩,hb⟩
  · obtain ⟨r,e⟩ := i.property
    exact ⟨.inl r,by change ((Sum.inl (x.name r) : Signal x.w x.g),x.variableBlock (x.name r))=(Sum.inl i.val,b); rw [e,home]⟩
  · exact ⟨.inr r,by change ((Sum.inl (x.name r) : Signal x.w x.g),x.predicateBlock (x.predicate r))=(Sum.inl i.val,b); rw [hn,hj,hb]⟩

theorem interface_bound (x : Shape) : x.partition.I ≤ 2*x.I := by
  classical
  let enc := fun (p : x.tree.Pin) => (covers x p).choose
  have emit (p : x.tree.Pin) : x.pairAt (enc p)=(asPair x.owners x.program p).val := (covers x p).choose_spec
  have inj : Function.Injective enc := fun p q h => (pairs_bijective x.owners x.program).injective
    (Subtype.ext ((emit p).symm.trans ((congrArg x.pairAt h).trans (emit q))))
  have bound := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_sum,Fintype.card_fin,actual_pins] at bound
  change interfaces x.owners x.program≤_
  omega

theorem incidence_hit (x : Shape) (b : Fin x.b) (a : x.tree.incidence b) :
    let i := x.port.symm a.val.1
    x.variableBlock i.val=b ∨ ∃ j, x.Hits i.val j ∧ x.predicateBlock j=b := by
  let i := x.port.symm a.val.1
  apply (on_port x i b).mp
  have e := (asPair x.owners x.program a.val).property
  change pinned x.owners x.program (addr (signal x.owners x.program a.val.1)) (x.tree.block a.val).val=true at e
  rw [a.property, ←x.port.apply_symm_apply a.val.1,signals] at e
  exact e

theorem incidence_ext (x : Shape) (b : Fin x.b) {a c : x.tree.incidence b}
    (same : (x.port.symm a.val.1).val=(x.port.symm c.val.1).val) : a=c := by
  have e : a.val.1=c.val.1 := x.port.symm.injective (Subtype.ext same)
  exact Subtype.ext ((pairs_bijective x.owners x.program).injective
    (Subtype.ext (Prod.ext (congrArg (signal x.owners x.program) e) (a.property.trans c.property.symm))))

theorem predicate_hit (x : Shape) (j : Fin x.v) (a : x.tree.incidence (x.predicateBlock j)) :
    x.Hits (x.port.symm a.val.1).val j := by
  rcases incidence_hit x _ a with bad|⟨l,hit,e⟩
  · exact (different x _ _ bad).elim
  · exact (predicate_injective x e) ▸ hit

theorem predicate_arity (x : Shape) (j : Fin x.v) :
    Fintype.card (x.tree.incidence (x.predicateBlock j)) ≤ (x.scope j).length := by
  classical
  let l := x.occurrences j
  let embed : (a : x.tree.incidence (x.predicateBlock j)) → {r // r∈l} := fun a =>
    ⟨(predicate_hit x j a).choose,by simp [l,Shape.occurrences,(predicate_hit x j a).choose_spec.2]⟩
  have inj : Function.Injective embed := by
    intro a c h
    have e := congrArg (fun r : {r // r∈l} => x.name r.val) h
    exact incidence_ext x _ ((predicate_hit x j a).choose_spec.1.symm.trans (e.trans (predicate_hit x j c).choose_spec.1))
  have unique : l.Nodup := (List.nodup_finRange _).filter _
  have card := Fintype.card_congr (List.Nodup.getEquiv l unique).symm
  have cap := Fintype.card_le_of_injective embed inj
  simpa only [Shape.scope,List.length_map,l,Fintype.card_fin] using cap.trans card.le

theorem other_arity (x : Shape) (b : Fin x.b) (other : ∀ j,x.predicateBlock j≠b) :
    Fintype.card (x.tree.incidence b)≤1 := by
  apply Fintype.card_le_one_iff.mpr
  intro a c
  have owner (z : x.tree.incidence b) : x.variableBlock (x.port.symm z.val.1).val=b :=
    (incidence_hit x b z).resolve_right (fun ⟨j,_,e⟩ => other j e)
  exact incidence_ext x b (variable_injective x ((owner a).trans (owner c).symm))

theorem geometry (x : Shape) (k : ℕ) (width : ∀ j, (x.scope j).length≤k) :
    x.partition.M≤8*x.I ∧ Monomial.SourceGraph.degree x.partition.data≤max k 3 := by
  obtain ⟨ed,deg⟩ := graph_degrees x.partition
  have m := interface_bound x
  refine ⟨by omega,deg.trans (max_le ?_ (Nat.le_max_right ..))⟩
  apply Finset.sup_le
  intro b _
  by_cases active : ∃ j, x.predicateBlock j=b
  · obtain ⟨j,rfl⟩ := active
    exact (predicate_arity x j).trans ((width j).trans (Nat.le_max_left ..))
  · have bound := other_arity x b (fun j e => active ⟨j,e⟩)
    exact bound.trans ((by decide : 1≤3).trans (Nat.le_max_right ..))

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.geometry
