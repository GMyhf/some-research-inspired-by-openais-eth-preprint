import Paper7.WilliamsHierarchyMachine

/-! Circuits are the chronological, fan-in-two source DAGs. Finite exceptional lengths
can be filled by compiling their full truth functions, including the unique empty input. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open CircuitEncoding BooleanExpressions ReductionLanguages Filter
def truthExpr:(n:ℕ)→((Fin n→Bool)→Bool)→Expr (Fin n)
  | 0,F=>.constant (F Fin.elim0)
  | n+1,F=>.or
      (.and (.not (.input 0)) ((truthExpr n (fun x=>F (Fin.cons false x))).map Fin.succ))
      (.and (.input 0) ((truthExpr n (fun x=>F (Fin.cons true x))).map Fin.succ))
theorem truthExpr_eval (n:ℕ) (F:(Fin n→Bool)→Bool) (x:Fin n→Bool):(truthExpr n F).eval x=F x:=by
  induction n with
  | zero=>apply congrArg F;funext i;exact i.elim0
  | succ n ih=>
    have full:Fin.cons (x 0) (x ∘ Fin.succ)=x:=by funext i;exact Fin.cases rfl (fun _=>rfl) i
    simp only [truthExpr,Expr.eval,Expr.eval_map,ih]
    cases bit:x 0 <;>simp only [Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,Bool.or_false,Bool.false_or] <;>
      rw [←bit,full]
theorem circuit_exists (L:Language) (n:ℕ):∃c:Circuit (Fin n),circuitAt L n c:=by
  classical
  let F:=fun x:Fin n→Bool=>decide (L ⟨n,x⟩)
  let t:=TruthComposition.ofExpr (truthExpr n F)
  refine ⟨fromTruth t,?_⟩;intro x;rw [(fromTruth_exact t x).2,TruthComposition.ofExpr_eval,truthExpr_eval]
  exact iff_of_eq decide_eq_true_eq
theorem ppoly_eventual (L:Language):Ppoly L ↔
    ∃a d:ℕ,∀ᶠn:ℕ in atTop,∃c:Circuit (Fin n),c.gates≤a*(n+1)^d ∧ circuitAt L n c:=by
  constructor
  · rintro ⟨a,d,h⟩;exact ⟨a,d,Eventually.of_forall h⟩
  · rintro ⟨a,d,ok⟩;obtain ⟨N,large⟩:=eventually_atTop.mp ok
    choose C H using circuit_exists L
    let b:=∑i:Fin N,(C i.val).gates
    refine ⟨b+a,d,?_⟩;intro n
    by_cases high:N≤n
    · obtain ⟨c,fee,right⟩:=large n high
      exact ⟨c,fee.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),right⟩
    · let i:Fin N:=⟨n,by omega⟩
      have small:(C n).gates≤b:=Finset.single_le_sum (f:=fun j:Fin N=>(C j.val).gates) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      have one:0<(n+1)^d:=pow_pos (Nat.succ_pos _) _
      exact ⟨C n,small.trans ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ one)),H n⟩
theorem hardness_negated (L:Language) (ε:ℝ):¬HardExponent L ε ↔
    ∀ᶠn:ℕ in atTop,∃c:Circuit (Fin n),circuitAt L n c ∧ (c.gates:ℝ)≤2^(ε*n):=by
  classical
  unfold HardExponent
  rw [eventually_atTop]
  push_neg
  rfl
theorem ne_nexp (L:Language) (h:NE L):NEXP L:=by
  obtain ⟨a,h⟩:=h;refine ⟨a,1,?_⟩;simpa only [pow_one] using h
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.ppoly_eventual
#print axioms Paper7.WilliamsHierarchy.hardness_negated
