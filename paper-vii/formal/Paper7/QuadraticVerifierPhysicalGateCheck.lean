import Paper7.QuadraticVerifierPhysicalGateHeaders

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitLanguages CircuitLanguages.Preparation ResidueHeaders ResidueVerdict
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def numberAt (W B : Term k):=(((next W).plus B).plus (.constant 1)).plus B
theorem numberAt_value (W B : Term k) (v : Fin k→ℕ):(numberAt W B).eval v=W.eval v+1+B.eval v+1+B.eval v:=rfl
def headers (W B : Term k):Formula k:=Formula.binary (· && ·) (ResidueHeaders.header (.constant 0) W) (ResidueHeaders.header (next W) B)
def check (N W G T B h : Term k):Family k:=
  .branch (extentT W G T B) N (both h ((headers W B).source h) (ResidueDeclared.code N G (numberAt W B) B (next h))) (put h false)

theorem testing (N W G T B h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g) (len : N.eval v=s.prefix_)
    (space : N.eval v≤h.eval v) (real : s.tags m):
    let out:=rows 0 m ((check N W G T B h).rows v)
    (out (h.eval v)=true ↔ s.Named (W.eval v) (G.eval v) (T.eval v) (B.eval v)) ∧ agree (h.eval v) out m:=by
  let W':=W.eval v;let G':=G.eval v;let T':=T.eval v;let B':=B.eval v
  have exact_:=recognized s m real W' G' T' B'
  by_cases ok:(extentT W G T B).eval v=N.eval v
  · have shape:extent W' G' T' B'=N.eval v:=(extent_value W G T B v).symm.trans ok
    have go:G'≤G'*(6+2*B'):=Nat.le_mul_of_pos_right _ (by omega)
    have head0:0+W'<N.eval v ∧ W'+1+B'<N.eval v ∧ W'+1+B'+1+B'+B'≤N.eval v ∧ G'≤N.eval v:=by unfold extent at shape;omega
    have ha:((headers W B).safe v (N.eval v)):=⟨header_safe _ _ _ _ head0.1,header_safe _ _ _ _ head0.2.1⟩
    have one:=formula (N.eval v) (headers W B) h v m ha space
    have two:=ResidueDeclared.result N G (numberAt W B) B (next h) v m head0.2.2.1 head0.2.2.2 (space.trans (Nat.le_succ _))
    obtain ⟨bit,keep⟩:=conjunction (N.eval v) h v m space _ _ _ _ one two m (fun _ _=>rfl)
    simp only [check,Family.rows,if_pos ok]
    refine ⟨?_,keep⟩;rw [bit,←exact_]
    change (((headers W B).value v m && decide (ExplicitAddress.numeric m (W'+1+B'+1+B') B'=G'))=true ↔ _)
    simp only [HeaderMatch,headers,Formula.binary_value,Bool.and_eq_true,header_iff,decide_eq_true_eq]
    exact ⟨fun ⟨⟨a,b⟩,n⟩=>⟨shape.trans len,a,b,n⟩,fun ⟨_,a,b,n⟩=>⟨⟨a,b⟩,n⟩⟩
  · obtain ⟨no_,keep⟩:=constant (N.eval v) h v m false m (fun _ _=>rfl)
    simp only [check,Family.rows,if_neg ok];refine ⟨?_,keep⟩
    rw [no_,←exact_];simp only [Bool.false_eq_true,false_iff]
    rintro ⟨size,_,_,_⟩;exact ok ((extent_value W G T B v).trans (size.trans len.symm))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.testing
