import Paper7.AlgebraPermissionBridgeGateTables

/-! Actual Boolean gate lists testing reachability and each individual
bridge after either kind of edge deletion. The readout is the test used
by the graph-only terminal, for arbitrary adjacency bits. -/
namespace Paper7.PermissionBridgeGateReach
open BooleanExpressions TruthComposition TruthInlining PermissionBridgeReach PermissionBridgeGateTables PermissionBridgeCycles

variable {n:ℕ}

def atMost (n:ℕ):ℕ:=5*n^2+n+n*(7*n^2+5*n)

def compute (e b:Option (Pair n))(root:Fin n):Bundle (Pair n) n:=
  let T:=table (mask e b)
  let R:=HamiltonianReachCircuit.compute Prod.fst incoming root n
  let E:=expand T.body (fun p:Pair n=>.inr (T.outputs (finProdFinEquiv p))) R.body
  ⟨E.length,E.body,fun v=>E.fresh (R.outputs v)⟩

theorem gates (e b:Option (Pair n))(root:Fin n):(compute e b root).length≤atMost n:=by
  simp only [compute,expand_length,HamiltonianReachCircuit.compute_length]
  have h:=mask_size e b
  simp [incoming,atMost,pow_two] at *;omega

def output (B:Bundle (Pair n) n)(G:Graph (Fin n))(v:Fin n):Bool:=
  B.body.run (TruthCNF.Gate.value (fun p=>G p.1 p.2)) (B.outputs v)

theorem exact_ (G:Graph (Fin n))(e b:Option (Pair n))(root v:Fin n):
    output (compute e b root) G v=true ↔ v∈component (shadowGraph e b G) root:=by
  let T:=table (mask e b)
  let R:=HamiltonianReachCircuit.compute Prod.fst incoming root n
  let map_:Pair n→Pair n⊕Fin T.length:=fun p=>.inr (T.outputs (finProdFinEquiv p))
  let bits:=fun p:Pair n=>G p.1 p.2
  have eq:(fun p:Pair n=>Sum.elim bits (T.body.run (TruthCNF.Gate.value bits)) (map_ p))=
      fun p=>shadowGraph e b G p.1 p.2:=by
    funext p
    exact (read (mask e b) bits p.1 p.2).trans (shadow_value e b G p.1 p.2)
  have h:=(expand_correct T.body map_ R.body bits).2 (R.outputs v)
  change _=R.body.run (TruthCNF.Gate.value (fun p=>Sum.elim bits (T.body.run (TruthCNF.Gate.value bits)) (map_ p))) (R.outputs v) at h
  rw [eq] at h
  exact (congrArg (fun q=>q=true) h) ▸ (PermissionBridgeReach.circuit (shadowGraph e b G) root v).2

def reached (e b:Option (Pair n))(root v:Fin n):Circuit (Pair n):=
  let B:=compute e b root;⟨B.length,B.body,B.outputs v⟩

def bridge (e:Option (Pair n))(j k:Fin n):Circuit (Pair n):=
  combine (fun present reached_=>present && !reached_) (ofExpr (mask e none j k)) (reached e (some (j,k)) j k)

theorem bridge_size (e:Option (Pair n))(j k:Fin n):(bridge e j k).length≤atMost n+6:=by
  have node:(mask e none j k).charge≤5:=by
    have unit(x y:Fin n):(arc e x y).charge=1:=by unfold arc;split <;> rfl
    simp [mask,Expr.charge,unit]
  unfold bridge;rw [combine_length,ofExpr_length];have hg:=gates e (some (j,k)) j
  change _+(compute e (some (j,k)) j).length+1≤_;omega

theorem bridge_bit (G:Graph (Fin n))(e:Option (Pair n))(j k:Fin n):
    (bridge e j k).eval (fun p=>G p.1 p.2)=isBridge (dropArc e G) j k:=by
  rw [bridge,combine_eval,ofExpr_eval,shadow_value]
  have hit:=exact_ G e (some (j,k)) j k
  change (shadow (dropArc e G) j k && !(output (compute e (some (j,k)) j) G k))=isBridge (dropArc e G) j k
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',isBridge,decide_eq_true_eq]
  constructor
  · rintro ⟨yes,no⟩
    exact ⟨yes,fun inside=>Bool.noConfusion (no.symm.trans (hit.mpr inside))⟩
  · rintro ⟨yes,no⟩
    exact ⟨yes,Bool.eq_false_iff.mpr (fun yes_=>no (hit.mp yes_))⟩

#print axioms gates
#print axioms exact_
#print axioms bridge_size
#print axioms bridge_bit
end Paper7.PermissionBridgeGateReach
