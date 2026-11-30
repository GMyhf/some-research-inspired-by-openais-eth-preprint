import Paper7.HamiltonianWitness
import Paper7.PermanentEncoding
import Mathlib.Tactic.Linarith

/-! Full weighted Hamiltonian-cycle CNF, including deterministic internal
gate witnesses, unique binary clocks, marker ownership, and sparse size. -/

namespace Paper7.HamiltonianCNF

open HamiltonianVerifier HamiltonianWitness MatchingPermutation DefinitionalCNF
open scoped BigOperators

variable {E : Type} [DecidableEq E] [Fintype E] {N k : ℕ}

abbrev Variables (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) :=
  Input E N k ⊕ Fin (compile (k:=k) src dst out incoming root edges).length

def base (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) : CNF (Variables src dst out incoming root edges k) :=
  TruthCNF.withOutput (compile src dst out incoming root edges).body
    (compile src dst out incoming root edges).output

abbrev Clones (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) :=
  CNFCloning.Clone (base src dst out incoming root edges k)

noncomputable def formula (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) : CNF (Clones src dst out incoming root edges k) :=
  CNFCloning.encode (base src dst out incoming root edges k)

noncomputable def edgeRoot (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) (e : E) : Clones src dst out incoming root edges k :=
  CNFCloning.root (base src dst out incoming root edges k) (.inl (.inl e))

theorem degree_three (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) :
    (∀ c∈formula src dst out incoming root edges k, c.length≤3) ∧
      (∀ v, CNFCloning.occurrences (formula src dst out incoming root edges k) v≤3) := by
  constructor
  · exact CNFCloning.encode_width _ (TruthCNF.output_size _ _).2
  · exact CNFCloning.occurrence_three _

variable {R : Type*} [CommSemiring R]

theorem weighted_cycles (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) (X : E → R) :
    (∑ y : {y : Clones src dst out incoming root edges k → Bool //
        Holds (formula src dst out incoming root edges k) y},
      ∏ e, if y.val (edgeRoot src dst out incoming root edges k e) then X e else 1)=
    ∑ z : CycleSet src dst, ∏ e, if z.val.val e then X e else 1 := by
  classical
  let p := compile (k:=k) src dst out incoming root edges
  trans ∑ v : {v : Variables src dst out incoming root edges k → Bool //
      Holds (base src dst out incoming root edges k) v},
    ∏ e, if v.val (.inl (.inl e)) then X e else 1
  · exact CNFCloning.weighted_parsimonious (base src dst out incoming root edges k)
      (fun v => ∏ e, if v (.inl (.inl e)) then X e else 1)
  · trans ∑ x : Accepted src dst out incoming root edges k, ∏ e, if edge x.val e then X e else 1
    · let eqv : {v : Variables src dst out incoming root edges k → Bool //
          Holds (base src dst out incoming root edges k) v} ≃
          Accepted src dst out incoming root edges k := TruthCNF.solutionEquiv p.body p.output
      exact Fintype.sum_equiv eqv
        (fun v => ∏ e, if v.val (.inl (.inl e)) then X e else (1:R))
        (fun x => ∏ e, if edge x.val e then X e else (1:R)) (fun _ => rfl)
    · exact weighted_verifier src dst out incoming root edges hE hout hin hk
        (fun z => ∏ e, if z e then X e else 1)

theorem support_card (src : E → Fin N) (out : Fin N → List E)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hd : ∀ v, (out v).length≤3) :
    Fintype.card E≤3*N := by
  classical
  have he : (Finset.univ : Finset E)=Finset.univ.biUnion (fun v => (out v).toFinset) := by
    ext e
    simp [hout]
  have hc := Finset.card_biUnion_le (s:=Finset.univ) (t:=fun v => (out v).toFinset)
  have hs : (∑ v : Fin N, (out v).toFinset.card)≤3*N := by
    calc
      _≤∑ _v : Fin N, 3 := Finset.sum_le_sum (fun v _ =>
        (List.toFinset_card_le (out v)).trans (hd v))
      _=3*N := by simp [Nat.mul_comm]
  rw [← he,Finset.card_univ] at hc
  exact hc.trans hs

omit [Fintype E] in
theorem sparse_program (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hedges : edges.length≤3*N)
    (hout : ∀ v, (out v).length≤3) (hin : ∀ v, (incoming v).length≤3) :
    (compile (k:=k) src dst out incoming root edges).length≤500*N*(k+1) := by
  have h := compile_length (k:=k) src dst out incoming root edges hout hin
  have hp : 1≤N := by have := root.isLt; omega
  have hm := Nat.mul_le_mul_right (6*k+5) hedges
  have hkN := Nat.mul_le_mul_right k hp
  nlinarith

theorem sparse_sizes (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hedges : edges.length≤3*N)
    (hE : Fintype.card E≤3*N)
    (hout : ∀ v, (out v).length≤3) (hin : ∀ v, (incoming v).length≤3) :
    Fintype.card (Clones src dst out incoming root edges k)≤6504*N*(k+1)+3 ∧
      (formula src dst out incoming root edges k).length≤8504*N*(k+1)+4 := by
  have ht := sparse_program (k:=k) src dst out incoming root edges hedges hout hin
  have hc := (TruthCNF.output_size (compile (k:=k) src dst out incoming root edges).body
    (compile (k:=k) src dst out incoming root edges).output).1
  have hw := (TruthCNF.output_size (compile (k:=k) src dst out incoming root edges).body
    (compile (k:=k) src dst out incoming root edges).output).2
  have hl := MatchingCNF.literal_count_bound _ 3 hw
  have hv : Fintype.card (Variables src dst out incoming root edges k)=
      Fintype.card E+N*k+(compile (k:=k) src dst out incoming root edges).length := by
    simp [Variables,Input,Fintype.card_prod,Nat.add_assoc]
  change (TruthCNF.withOutput _ _).length≤_ at hc
  constructor
  · rw [CNFCloning.clone_card,hv]
    change Fintype.card E+N*k+(compile (k:=k) src dst out incoming root edges).length+
      ((TruthCNF.withOutput _ _).map List.length).sum≤_
    nlinarith
  · unfold formula
    rw [CNFCloning.encode_size,hv]
    change (TruthCNF.withOutput _ _).length+
      (Fintype.card E+N*k+(compile (k:=k) src dst out incoming root edges).length)+
      ((TruthCNF.withOutput _ _).map List.length).sum≤_
    nlinarith

#print axioms degree_three
#print axioms weighted_cycles
#print axioms support_card
#print axioms sparse_program
#print axioms sparse_sizes

end Paper7.HamiltonianCNF
