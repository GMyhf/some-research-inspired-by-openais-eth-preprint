import Paper7.CircuitBlocksBoundaryNetwork
import Paper7.CircuitBlocksBoundaryModel

namespace Paper7.CircuitBlocks.Boundary
open scoped BigOperators
open SharedCircuit TruthCNF NativeNetwork

def point (O : Owners w g B) (p : Program (Gate (Fin w)) g) (b : Fin B)
    (y : (chain O p).incidence b→Bool) (q : {s : (placement O p).Port // (placement O p).Touches p b s}):Bool:=y (position O p b q)

noncomputable def localCount (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):(chain O p).Table (R:=ℤ):=
  fun b y=>(placement O p).entry p o ((placement O p).pad p b (point O p b y)) b

theorem entry_value (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g) (a : (placement O p).Port→Bool) (b : Fin B):
    localCount O p o b (fun q=>a q.val.1)=((placement O p).entry p o a b:ℤ):=by
  exact congrArg Nat.cast ((placement O p).incident_entry p o b a)

noncomputable def graph (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):Net ℤ:=(chain O p).network (localCount O p o)
theorem count (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):
    contraction (graph O p o)=(Nat.card {x : Fin w→Bool // p.run (Gate.value x) o=true}:ℤ):=by
  classical
  rw [graph,Chain.contraction]
  trans ∑a:(placement O p).Port→Bool,∏b,((placement O p).entry p o a b:ℤ)
  · apply Finset.sum_congr (congrArg (@Finset.univ ((placement O p).Port→Bool)) (Subsingleton.elim _ _));intro a _
    exact Finset.prod_congr rfl (fun b _=>entry_value O p o a b)
  · exact_mod_cast (placement O p).contraction p o (legal O p)

noncomputable def localSupport (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):(chain O p).Table (R:=ℤ):=
  fun b y=>if 0<localCount O p o b y then 1 else 0
noncomputable def supportGraph (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):Net ℤ:=(chain O p).network (localSupport O p o)

theorem support_value (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):
    contraction (supportGraph O p o)=((∑a:(placement O p).Port→Bool,∏b,(placement O p).support p o a b:ℕ):ℤ):=by
  classical
  rw [supportGraph,Chain.contraction,Nat.cast_sum];apply Finset.sum_congr (congrArg (@Finset.univ ((placement O p).Port→Bool)) (Subsingleton.elim _ _));intro a _
  rw [Nat.cast_prod];apply Finset.prod_congr rfl;intro b _
  rw [localSupport,entry_value,Placed.Placement.support]
  split <;>split <;>simp_all

theorem support_positive (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):
    0<contraction (supportGraph O p o)↔∃x : Fin w→Bool,p.run (Gate.value x) o=true:=by
  classical
  let P:=placement O p;let C:CircuitBlocks.Copies P.Port:=⟨fun _=>0,fun _ i=>i.elim0⟩
  let addr:P.attach C:=fun _ _=>0
  have pos:=P.support_positive p o (legal O p) C addr
  rw [Placed.Placement.supportRoot,C.physical_sum addr (fun b a=>P.support p o a b)] at pos
  rw [support_value,Int.natCast_pos];exact pos

theorem support_precision (O : Owners w g B) (p : Program (Gate (Fin w)) g) (o : Fin g):
    let Z:=contraction (supportGraph O p o);let M:=Fintype.card (graph O p o).E
    0≤Z ∧ Z≤(2:ℤ)^M ∧ Z % (2:ℤ)^(M+1)=Z:=by
  classical
  let C:=chain O p;let P:=placement O p;let M:=Fintype.card (C.Wire×Bool)
  let z:=∑a:P.Port→Bool,∏b,P.support p o a b
  have bound:=P.support_bound p o
  let root: P.Port→C.Wire×Bool:=fun q=>(.inl ⟨q,0⟩,false)
  have inj:Function.Injective root:=by intro q t eq;exact congrArg Sigma.fst (Sum.inl.inj (congrArg Prod.fst eq))
  have cap:Fintype.card P.Port≤M:=Fintype.card_le_of_injective root inj
  have bound':z≤2^M:=bound.trans (Nat.pow_le_pow_right (by decide) cap)
  have zle:(z:ℤ)≤2^M:=by exact_mod_cast bound'
  change 0≤contraction (supportGraph O p o) ∧ contraction (supportGraph O p o)≤2^M ∧ _=_
  rw [support_value];change 0≤(z:ℤ) ∧ (z:ℤ)≤2^M ∧ (z:ℤ)%(2:ℤ)^(M+1)=z
  have pos:(0:ℤ)<2^M:=by positivity
  exact ⟨Int.natCast_nonneg _,zle,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [pow_succ];omega)⟩

end Paper7.CircuitBlocks.Boundary
#print axioms Paper7.CircuitBlocks.Boundary.count
#print axioms Paper7.CircuitBlocks.Boundary.support_precision

