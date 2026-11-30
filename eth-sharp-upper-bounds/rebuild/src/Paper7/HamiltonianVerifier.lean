import Paper7.ClockTest
import Paper7.MatchingCNF
import Paper7.WeightedCNF

/-! An actual linear-size nonwrapping-clock verifier on explicit sparse
arc lists, compiled to a shared binary Boolean program. -/

namespace Paper7.HamiltonianVerifier

open SharedCircuit TruthComposition BooleanExpressions FiniteThreshold MatchingPermutation

variable {E : Type} [DecidableEq E] {N k : ℕ}

abbrev Input (E : Type) (N k : ℕ) := E ⊕ (Fin N×Fin k)

def clock (x : Input E N k → Bool) (v : Fin N) : Fin k → Bool := fun i => x (.inr (v,i))
def edge (x : Input E N k → Bool) : E → Bool := fun e => x (.inl e)

theorem number_false (k : ℕ) : number (fun _ : Fin k => false)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [number] using ih

theorem number_zero (x : Fin k → Bool) : number x=0 ↔ ∀ i, x i=false := by
  constructor
  · intro h
    have he := number_injective k (h.trans (number_false k).symm)
    exact congrFun he
  · intro h
    rw [funext h,number_false]

def rootExpr (root : Fin N) : Expr (Input E N k) :=
  BooleanExpressions.all (List.ofFn (fun i : Fin k => .not (.input (.inr (root,i)))))

omit [DecidableEq E] in
theorem rootExpr_correct (root : Fin N) (x : Input E N k → Bool) :
    (rootExpr root).eval x=true ↔ number (clock x root)=0 := by
  simp [rootExpr,BooleanExpressions.all_eval,Expr.eval,number_zero,clock]

omit [DecidableEq E] in
theorem rootExpr_charge (root : Fin N) : (rootExpr (E:=E) (k:=k) root).charge=4*k+1 := by
  simp [rootExpr,BooleanExpressions.all_charge,List.map_ofFn,Expr.charge,List.sum_ofFn]
  omega

def headExpr (out incoming : Fin N → List E) (root : Fin N) : Expr (Input E N k) :=
  .and ((WeightedCNF.sourceExpr (MatchingCNF.formula out incoming)).map Sum.inl) (rootExpr root)

theorem head_correct (out incoming : Fin N → List E) (root : Fin N)
    (x : Input E N k → Bool) : (headExpr out incoming root).eval x=true ↔
      DefinitionalCNF.Holds (MatchingCNF.formula out incoming) (edge x) ∧ number (clock x root)=0 := by
  simp only [headExpr,Expr.eval,Bool.and_eq_true,Expr.eval_map,WeightedCNF.sourceExpr_eval,
    rootExpr_correct]
  rfl

theorem head_charge (out incoming : Fin N → List E) (root : Fin N)
    (hout : ∀ v, (out v).length≤3) (hin : ∀ v, (incoming v).length≤3) :
    (headExpr (k:=k) out incoming root).charge≤360*N+4*k+4 := by
  have hc := MatchingCNF.clause_count out incoming 3 hout hin
  have hw : ∀ c∈MatchingCNF.formula out incoming, c.length≤3 :=
    MatchingCNF.clause_width out incoming 3 hout hin
  have hl := MatchingCNF.literal_count_bound (MatchingCNF.formula out incoming) 3 hw
  have hs := WeightedCNF.sourceExpr_charge (MatchingCNF.formula out incoming)
  simp only [headExpr,Expr.charge,Expr.charge_map,rootExpr_charge]
  omega

def arc (src dst : E → Fin N) (root : Fin N) (e : E) : Circuit (Input E N k) :=
  if dst e=root then TruthComposition.constant true else
    ClockTest.guarded k (fun i => .inr (src e,i)) (fun i => .inr (dst e,i)) (.inl e)

omit [DecidableEq E] in
theorem arc_length (src dst : E → Fin N) (root : Fin N) (e : E) :
    (arc (k:=k) src dst root e).length≤6*k+4 := by
  unfold arc
  split
  · simp [TruthComposition.constant]
  · rw [ClockTest.guarded_length]

omit [DecidableEq E] in
theorem arc_correct (src dst : E → Fin N) (root : Fin N) (e : E)
    (x : Input E N k → Bool) : (arc src dst root e).eval x=true ↔
      edge x e=true → dst e≠root → number (clock x (dst e))=number (clock x (src e))+1 := by
  unfold arc
  split <;> rename_i h
  · simp [TruthComposition.constant,Circuit.eval,Program.run,TruthCNF.Gate.value,h]
  · rw [ClockTest.guarded_correct]
    exact ⟨fun ht hs _ => ht hs,fun ht hs => ht hs h⟩

def compile (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) : Circuit (Input E N k) :=
  combine (· && ·) (ofExpr (headExpr out incoming root))
    (TruthComposition.all (edges.map (arc src dst root)))

theorem compile_correct (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (x : Input E N k → Bool) : (compile src dst out incoming root edges).eval x=true ↔
      Cover src dst (edge x) ∧ number (clock x root)=0 ∧
      ∀ e, edge x e=true → dst e≠root → number (clock x (dst e))=number (clock x (src e))+1 := by
  simp only [compile,combine_eval,Bool.and_eq_true,ofExpr_eval,head_correct,
    TruthComposition.all_eval,List.forall_mem_map,arc_correct,MatchingCNF.holds_iff src dst out incoming hout hin]
  simp only [hE,forall_const]
  exact and_assoc

theorem list_sum_bound {A : Type*} (as : List A) (f : A → ℕ) (B : ℕ)
    (h : ∀ a∈as, f a≤B) : (as.map f).sum≤as.length*B := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem compile_length (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E)
    (hout : ∀ v, (out v).length≤3) (hin : ∀ v, (incoming v).length≤3) :
    (compile (k:=k) src dst out incoming root edges).length≤
      360*N+4*k+6+edges.length*(6*k+5) := by
  have hh := head_charge (k:=k) out incoming root hout hin
  have he := list_sum_bound edges (fun e => (arc (k:=k) src dst root e).length) (6*k+4)
    (fun e _ => arc_length src dst root e)
  simp only [compile,combine_length,ofExpr_length,TruthComposition.all_length,
    List.map_map,List.length_map,Function.comp_def]
  have hmul : edges.length*(6*k+5)=edges.length*(6*k+4)+edges.length := by
    rw [show 6*k+5=(6*k+4)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

omit [DecidableEq E] in
/-- The edge clauses are precisely the legal nonwrapping clock relation
of the supported permutation, including the one exempt root-entering edge. -/
theorem clock_iff (src dst : E → Fin N) (root : Fin N) (z : E → Bool)
    (hz : Cover src dst z) (D : Fin N → Fin k → Bool) :
    (number (D root)=0 ∧ ∀ e, z e=true → dst e≠root → number (D (dst e))=number (D (src e))+1) ↔
      HamiltonianClock.BitLegal (perm src dst z hz) root k D := by
  constructor
  · rintro ⟨hroot,h⟩
    refine ⟨hroot,?_⟩
    intro v hv
    have he := chosen_spec src dst z hz v
    have hh := h (chosen src dst z hz v) he.2 hv
    simpa only [he.1] using hh
  · rintro ⟨hroot,h⟩
    refine ⟨hroot,?_⟩
    intro e he hr
    have hs := chosen_unique src dst z hz (src e) e ⟨rfl,he⟩
    have hd : perm src dst z hz (src e)=dst e := congrArg dst hs.symm
    have hh := h (src e) (by rwa [hd])
    rwa [hd] at hh

#print axioms head_correct
#print axioms head_charge
#print axioms arc_correct
#print axioms compile_correct
#print axioms compile_length
#print axioms clock_iff

end Paper7.HamiltonianVerifier
