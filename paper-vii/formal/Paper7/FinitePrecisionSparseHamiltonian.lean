import Paper7.FinitePrecisionCubePorts
import Paper7.FinitePrecisionStreamHamiltonian

/-! The actual sparse Hamiltonian normal-form example as a charged
two-bit Boolean circuit. Only allowed arcs occur as weight inputs. -/

namespace Paper7.HamiltonianSparse
open TreeDescent HamiltonianVerifier PermanentEncoding CNFCloning DefinitionalCNF
  IntegerPorts IntegerCircuit BinaryPanel WordSimulation
open scoped BigOperators Classical

variable {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N)
  (hout:∀v,(GraphEdgeLists.out G v).length≤3)
  (hin:∀v,(GraphEdgeLists.incoming G v).length≤3)

def sizeBound := 2000*N*(Nat.clog 2 N+1)+4

include hout hin in
theorem cnf_size :
    Fintype.card (HamiltonianPorts.Variables G root)≤sizeBound (N:=N) ∧
      (HamiltonianPorts.formula G root).length≤sizeBound (N:=N) := by
  let k:=Nat.clog 2 N
  let c:=LinearHamiltonian.compile (k:=k) (src G) (dst G) (GraphEdgeLists.out G)
    (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G)
  have ho:(∑v,(GraphEdgeLists.out G v).length)≤3*N := by
    calc
      _≤∑_v:Fin N,3:=Finset.sum_le_sum (fun v _=>hout v)
      _=3*N:=by simp [Nat.mul_comm]
  have hi:(∑v,(GraphEdgeLists.incoming G v).length)≤3*N := by
    calc
      _≤∑_v:Fin N,3:=Finset.sum_le_sum (fun v _=>hin v)
      _=3*N:=by simp [Nat.mul_comm]
  have he: Fintype.card (Edge G)≤3*N :=
    HamiltonianCNF.support_card (src G) (GraphEdgeLists.out G) (GraphEdgeLists.mem_out G) hout
  have hel: (GraphEdgeLists.all G).length≤3*N:=GraphEdgeLists.all_length G hout
  have pos:1≤N:=by have :=root.isLt;omega
  have ht:c.length≤100*N*(k+1):=by
    have h:=LinearHamiltonian.compile_length (k:=k) (src G) (dst G) (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G)
    have hm:=Nat.mul_le_mul_right (6*k+5) hel
    have hk:=Nat.mul_le_mul_right k pos
    change c.length≤_ at h
    nlinarith
  have hc:=(TruthCNF.output_size c.body c.output).1
  have hw:=(TruthCNF.output_size c.body c.output).2
  have hl:=MatchingCNF.literal_count_bound _ 3 hw
  have hv: Fintype.card (LinearHamiltonian.Raw (src G) (dst G) (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k)=
      Fintype.card (Edge G)+N*k+c.length:=by
    simp [LinearHamiltonian.Raw,Input,Fintype.card_prod,Nat.add_assoc,c]
  constructor
  · change Fintype.card (Clone (LinearHamiltonian.base (src G) (dst G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k))≤_
    rw [clone_card,hv]
    change Fintype.card (Edge G)+N*k+c.length+
      ((TruthCNF.withOutput c.body c.output).map List.length).sum≤sizeBound
    dsimp [sizeBound]
    nlinarith
  · change (encode (LinearHamiltonian.base (src G) (dst G) (GraphEdgeLists.out G)
      (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k)).length≤_
    rw [encode_size,hv]
    change (TruthCNF.withOutput c.body c.output).length+
      (Fintype.card (Edge G)+N*k+c.length)+
      ((TruthCNF.withOutput c.body c.output).map List.length).sum≤sizeBound
    dsimp [sizeBound]
    nlinarith

noncomputable def weights (X:Edge G→ℤ) :=
  WeightedInjection.weights (HamiltonianPorts.mark G root) X

noncomputable def wire : Circuit ℤ (HamiltonianValues.Mark G root⊕Edge G)
    ((HamiltonianPorts.Variables G root×Bool)⊕HamiltonianValues.Mark G root) :=
  WeightedPortWiring.circuit (HamiltonianPorts.mark G root) id

noncomputable def circuit : Circuit ℤ (HamiltonianValues.Mark G root⊕Edge G) Unit :=
  .seq (wire G root) (BooleanPortCircuit.expr (HamiltonianPorts.formula G root)).compile

def extend (X:Edge G→ℤ) (e:Fin N×Fin N) : ℤ:=
  if h:G e.1 e.2=true then X ⟨e,h⟩ else 0

theorem weights_same (X:Edge G→ℤ) : weights G root X=HamiltonianPorts.weights G root (extend G X) := by
  have eq:(fun e:Edge G=>extend G X e.val)=X:=by funext e;simp [extend,e.property]
  simp only [weights,HamiltonianPorts.weights,eq]

theorem front (X:Edge G→ℤ) (z:HamiltonianValues.Mark G root→ℤ) :
    (wire G root).run (Sum.elim z X)=inputs (HamiltonianPorts.formula G root) (weights G root X) z := by
  rw [←run_id]
  exact WeightedPortWiring.value (RingHom.id ℤ) _ _ _

theorem value (X:Edge G→ℤ) (z:HamiltonianValues.Mark G root→ℤ) :
    (circuit G root).run (Sum.elim z X) ()=
      MvPolynomial.eval z (HamiltonianPorts.markerPolynomial G root (extend G X)) := by
  change (BooleanPortCircuit.expr (HamiltonianPorts.formula G root)).compile.run
    ((wire G root).run _) ()=_
  rw [front,evaluates,BooleanPortCircuit.correct,weights_same]
  rfl

theorem range (X:Edge G→ℤ) (hx:∀e,|X e|≤1) (y:HamiltonianValues.Mark G root→Bool) :
    |(circuit G root).run (Sum.elim (bpoint (HamiltonianPorts.formula G root) y) X) ()|≤1 := by
  have hw:∀v b,|weights G root X v b|≤1:=by
    intro v b
    unfold weights WeightedInjection.weights
    split_ifs <;> first | exact hx _ | norm_num
  have h:=CubePorts.whole (HamiltonianPorts.formula G root) (weights G root X) y hw
    (CubePorts.clone_active _)
  change |(BooleanPortCircuit.expr (HamiltonianPorts.formula G root)).compile.run
    ((wire G root).run _) ()|≤_
  rw [front,Expr.compile_value]
  exact CubeExpressions.top _ _ h

include hout hin in
theorem two_bit_circuit (X:Edge G→ℤ) (hx:∀e,|X e|≤1) (y:HamiltonianValues.Mark G root→Bool) :
    let p:=IntegerCircuit.compile 2 (circuit G root)
    let z:=bpoint (HamiltonianPorts.formula G root) y
    p.gates≤2+270*(202*sizeBound (N:=N)+1) ∧
      (bitWord (fun j=>p.run (words 2 (Sum.elim z X)) ((),j))).toInt=
        MvPolynomial.eval z (HamiltonianPorts.markerPolynomial G root (extend G X)) := by
  let F:=HamiltonianPorts.formula G root
  have ar:=HamiltonianPorts.local_arity G root
  have hc:(circuit G root).gates≤boolPrice F:=by
    rw [circuit,Circuit.gates,wire,WeightedPortWiring.cost,zero_add]
    exact BooleanPortCircuit.cost F ar.1 ar.2
  obtain ⟨hv,hf⟩:=cnf_size G root hout hin
  have bound:boolPrice F≤202*sizeBound (N:=N)+1:=by
    dsimp [boolPrice,F]
    omega
  refine ⟨(IntegerCircuit.cost _).trans ?_,?_⟩
  · change 2+(circuit G root).gates*270≤2+270*(202*sizeBound+1)
    rw [Nat.mul_comm 270]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc.trans bound)) _
  · have h:|(circuit G root).run (Sum.elim (bpoint F y) X) ()|≤(2:ℤ)^0:=by
      simpa using range G root X hx y
    exact (IntegerCircuit.signed _ _ () 0 h).trans (value G root X _)

include hout hin in
theorem input_bits :
    Fintype.card ((HamiltonianValues.Mark G root⊕Edge G)×Fin 2)≤
      6*sizeBound (N:=N)+6*N := by
  have ar:=(HamiltonianPorts.local_arity G root).1
  have hf:=(cnf_size G root hout hin).2
  have hm:Fintype.card (HamiltonianValues.Mark G root)≤3*(HamiltonianPorts.formula G root).length := by
    change Fintype.card ((c:Fin (HamiltonianPorts.formula G root).length)×
      Fin ((HamiltonianPorts.formula G root)[c].length))≤_
    simp only [Fintype.card_sigma,Fintype.card_fin]
    calc
      _≤∑_c:Fin (HamiltonianPorts.formula G root).length,3:=
        Finset.sum_le_sum (fun c _=>ar _ (List.getElem_mem _))
      _=3*(HamiltonianPorts.formula G root).length:=by simp [Nat.mul_comm]
  have he:=HamiltonianCNF.support_card (src G) (GraphEdgeLists.out G)
    (GraphEdgeLists.mem_out G) hout
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

#print axioms cnf_size
#print axioms value
#print axioms range
#print axioms two_bit_circuit
#print axioms input_bits
end Paper7.HamiltonianSparse
