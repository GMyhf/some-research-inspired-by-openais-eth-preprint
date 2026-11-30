import Paper7.MatchingCircuit
import Paper7.HamiltonianSoft

/-! Complete-support refinement of G3: the exactly-one checks use a
linear shared state machine, and the nonwrapping clock costs O(log N)
per actual arc. The full weighted CNF retains unique extensions. -/

namespace Paper7.LinearHamiltonian

open SharedCircuit TruthComposition TruthInlining HamiltonianVerifier HamiltonianWitness
open scoped BigOperators

def renameInput {I J : Type} (f : I → J) (c : Circuit I) : Circuit J :=
  let t := expand .empty (fun i => Sum.inl (f i)) c.body
  ⟨t.length,t.body,t.fresh c.output⟩

theorem rename_length {I J : Type} (f : I → J) (c : Circuit I) :
    (renameInput f c).length=c.length := by simp [renameInput,expand_length]

theorem rename_correct {I J : Type} (f : I → J) (c : Circuit I) (x : J → Bool) :
    (renameInput f c).eval x=c.eval (x ∘ f) :=
  (expand_correct .empty (fun i => Sum.inl (f i)) c.body x).2 c.output

variable {E : Type} [DecidableEq E] {N k : ℕ}

def compile (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) : Circuit (Input E N k) :=
  combine (· && ·)
    (combine (· && ·) (renameInput Sum.inl (MatchingCircuit.compile out incoming))
      (ofExpr (rootExpr root)))
    (all (edges.map (arc src dst root)))

theorem compile_correct (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (x : Input E N k → Bool) :
    (compile src dst out incoming root edges).eval x=true ↔
      (HamiltonianVerifier.compile src dst out incoming root edges).eval x=true := by
  rw [HamiltonianVerifier.compile_correct src dst out incoming root edges hE hout hin x]
  simp only [compile,combine_eval,Bool.and_eq_true,rename_correct,ofExpr_eval,rootExpr_correct,
    all_eval,List.forall_mem_map,arc_correct,
    MatchingCircuit.compile_correct src dst out incoming hout hin]
  change (MatchingPermutation.Cover src dst (edge x) ∧ _ ) ∧ _ ↔ _
  simp only [hE,forall_const]
  exact and_assoc

theorem compile_length (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) :
    (compile (k:=k) src dst out incoming root edges).length≤
      5*(∑ v, (out v).length)+5*(∑ v, (incoming v).length)+6*N+4*k+5+
        edges.length*(6*k+5) := by
  have hh := MatchingCircuit.compile_length out incoming
  have he := HamiltonianVerifier.list_sum_bound edges
    (fun e => (arc (k:=k) src dst root e).length) (6*k+4) (fun e _ => arc_length src dst root e)
  simp only [compile,combine_length,rename_length,ofExpr_length,rootExpr_charge,
    all_length,List.map_map,Function.comp_def,List.length_map]
  have hm : edges.length*(6*k+5)=edges.length*(6*k+4)+edges.length := by
    rw [show 6*k+5=(6*k+4)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

variable [Fintype E]

abbrev Raw (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) :=
  Input E N k ⊕ Fin (compile (k:=k) src dst out incoming root edges).length

def base (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) : DefinitionalCNF.CNF (Raw src dst out incoming root edges k) :=
  TruthCNF.withOutput (compile src dst out incoming root edges).body
    (compile src dst out incoming root edges).output

abbrev Variables (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) := CNFCloning.Clone (base src dst out incoming root edges k)

noncomputable def formula (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) : DefinitionalCNF.CNF (Variables src dst out incoming root edges k) :=
  CNFCloning.encode (base src dst out incoming root edges k)

noncomputable def edgeRoot (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) (e : E) : Variables src dst out incoming root edges k :=
  CNFCloning.root (base src dst out incoming root edges k) (.inl (.inl e))

noncomputable def solutionEquiv (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) :
    {y : Variables src dst out incoming root edges k → Bool //
      DefinitionalCNF.Holds (formula src dst out incoming root edges k) y} ≃ CycleSet src dst :=
  (CNFCloning.solutionEquiv (base src dst out incoming root edges k)).trans
    ((TruthCNF.solutionEquiv (compile src dst out incoming root edges).body
      (compile src dst out incoming root edges).output).trans
      ((Equiv.subtypeEquivRight (compile_correct src dst out incoming root edges hE hout hin)).trans
        (cycleEquiv src dst out incoming root edges hE hout hin hk)))

variable {R : Type*} [CommSemiring R]

theorem weighted_cycles (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) (U : E → Bool → R) :
    (∑ y : {y : Variables src dst out incoming root edges k → Bool //
      DefinitionalCNF.Holds (formula src dst out incoming root edges k) y},
      ∏ e, U e (y.val (edgeRoot src dst out incoming root edges k e)))=
    ∑ z : CycleSet src dst, ∏ e, U e (z.val.val e) := by
  exact Fintype.sum_equiv (solutionEquiv src dst out incoming root edges hE hout hin hk)
    _ _ (fun _ => rfl)

theorem graph_size (G : Fin N → Fin N → Bool) (root : Fin N) :
    Fintype.card (Variables (PermanentEncoding.src G) (PermanentEncoding.dst G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k)≤
        1000*(N+1)^2*(k+1) ∧
    (formula (PermanentEncoding.src G) (PermanentEncoding.dst G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k).length≤
        1000*(N+1)^2*(k+1) := by
  have he : Fintype.card (PermanentEncoding.Edge G)≤N^2 := by
    calc
      _≤Fintype.card (Fin N×Fin N) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _=N^2 := by simp [pow_two]
  obtain ⟨ho,hi⟩ := MatchingCircuit.graph_lengths G
  have hel : (GraphEdgeLists.all G).length≤N^2 := by
    simpa only [GraphEdgeLists.all,List.length_flatMap,List.sum_ofFn,← List.ofFn_id,
      List.map_ofFn,Function.comp_def] using ho
  let c := compile (k:=k) (PermanentEncoding.src G) (PermanentEncoding.dst G)
    (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G)
  have ht : c.length≤40*(N+1)^2*(k+1) := by
    have h := compile_length (k:=k) (PermanentEncoding.src G) (PermanentEncoding.dst G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G)
    have hm := Nat.mul_le_mul_right (6*k+5) hel
    dsimp only [c]
    nlinarith
  have hc := (TruthCNF.output_size c.body c.output).1
  have hw := (TruthCNF.output_size c.body c.output).2
  have hl := MatchingCNF.literal_count_bound _ 3 hw
  have hv : Fintype.card (Raw (PermanentEncoding.src G) (PermanentEncoding.dst G)
      (GraphEdgeLists.out G) (GraphEdgeLists.incoming G) root (GraphEdgeLists.all G) k)=
      Fintype.card (PermanentEncoding.Edge G)+N*k+c.length := by
    simp [Raw,Input,Fintype.card_prod,Nat.add_assoc,c]
  constructor
  · rw [CNFCloning.clone_card,hv]
    change Fintype.card (PermanentEncoding.Edge G)+N*k+c.length+
      ((TruthCNF.withOutput c.body c.output).map List.length).sum≤_
    nlinarith
  · unfold formula
    rw [CNFCloning.encode_size,hv]
    change (TruthCNF.withOutput c.body c.output).length+
      (Fintype.card (PermanentEncoding.Edge G)+N*k+c.length)+
      ((TruthCNF.withOutput c.body c.output).map List.length).sum≤_
    nlinarith

#print axioms compile_correct
#print axioms compile_length
#print axioms solutionEquiv
#print axioms weighted_cycles
#print axioms graph_size

end Paper7.LinearHamiltonian
