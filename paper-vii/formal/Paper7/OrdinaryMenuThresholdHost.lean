import Paper7.DynamicThreshold
import Paper7.CNFCloningMarked
/-! The same linear comparison circuit and its fixed occurrence-cloned CNF
serve every binary threshold. Each threshold bit controls exactly one unary
literal on a distinct, unused root copy of an original comparator input. -/
noncomputable section
namespace Paper7.OrdinaryMenuThreshold
open SharedCircuit BooleanExpressions DefinitionalCNF
open scoped Classical
abbrev Input (n:ℕ):=Fin n⊕Fin n
def expr (n:ℕ):Expr (Input n):=DynamicThreshold.less Sum.inl Sum.inr
def gate (n:ℕ):=BooleanExpressions.build (expr n) .empty
abbrev Vars (n:ℕ):=Input n⊕Fin (gate n).length
def source (n:ℕ):CNF (Vars n):=withOutput (gate n).body (gate n).output
abbrev port (n:ℕ) (j:Fin n):Vars n:=.inl (.inr j)
def spot (n:ℕ) (j:Fin n):CNFCloning.Clone (source n):=CNFCloning.root (source n) (port n j)
def pin {n:ℕ} (b:Fin n→Bool):CNF (CNFCloning.Clone (source n)):=List.ofFn (fun j=>[(spot n j,b j)])
def formula {n:ℕ} (b:Fin n→Bool):CNF (CNFCloning.Clone (source n)):=CNFCloning.encode (source n)++pin b

theorem gates (n:ℕ):(gate n).length=23*n+1:=by
  simpa only [gate,expr,zero_add,DynamicThreshold.less_charge] using build_length (expr n) (.empty)

theorem accepts {n:ℕ} (x:Input n→Bool):
    (gate n).body.run (BoolGate.interpret x) (gate n).output=true ↔
      FiniteThreshold.number (x∘Sum.inl)<FiniteThreshold.number (x∘Sum.inr):=by
  unfold gate;rw [(build_correct (expr n) .empty x).2];exact DynamicThreshold.less_correct _ _ x
theorem pin_value {n:ℕ} (b:Fin n→Bool) (v:CNFCloning.Clone (source n)→Bool):
    Holds (pin b) v ↔ ∀j,v (spot n j)=b j:=by
  have single (i:Fin n):clauseValue v [(spot n i,b i)]=true ↔ v (spot n i)=b i:=by cases b i <;>simp [clauseValue,literalValue]
  change (∀c∈List.ofFn (fun j=>[(spot n j,b j)]),clauseValue v c=true) ↔ _
  simp only [List.forall_mem_ofFn_iff,single]
def cmpModels (n:ℕ):={y:CNFCloning.Clone (source n)→Bool//Holds (CNFCloning.encode (source n)) y}
def evalEquiv (n:ℕ):cmpModels n≃{x:Input n→Bool//(gate n).body.run (BoolGate.interpret x) (gate n).output=true}:=
  (CNFCloning.solutionEquiv (source n)).trans (DefinitionalCNF.solutionEquiv (gate n).body (gate n).output)
theorem actual_bit (n:ℕ) (y:cmpModels n) (i:Fin n):(evalEquiv n y).val (.inr i)=y.val (spot n i):=rfl

def allowed {n:ℕ} (b:Fin n→Bool):={x:Fin n→Bool//FiniteThreshold.number x<FiniteThreshold.number b}
def models {n:ℕ} (b:Fin n→Bool):={y:CNFCloning.Clone (source n)→Bool//Holds (formula b) y}
def witnesses {n:ℕ} (b:Fin n→Bool):models b≃allowed b where
  toFun y:=by
    have h:=(holds_append (CNFCloning.encode (source n)) (pin b) y.val).mp y.property
    let v:=evalEquiv n ⟨y.val,h.1⟩
    have fixed_:v.val∘Sum.inr=b:=funext ((pin_value b y.val).mp h.2)
    exact ⟨v.val∘Sum.inl,fixed_ ▸ (accepts v.val).mp v.property⟩
  invFun x:=by
    let z:Input n→Bool:=Sum.elim x.val b
    let v:= (evalEquiv n).symm ⟨z,(accepts z).mpr x.property⟩
    refine ⟨v.val,(holds_append _ _ _).mpr ⟨v.property,(pin_value b v.val).mpr (fun j=>?_)⟩⟩
    exact (actual_bit n v j).symm.trans (congrArg (fun s=>s.val (.inr j)) ((evalEquiv n).apply_symm_apply ⟨z,(accepts z).mpr x.property⟩))
  left_inv y:=by
    have hh:=(holds_append _ _ _).mp y.property
    let v:cmpModels n:=⟨y.val,hh.1⟩
    let e:=evalEquiv n
    let x:=e v
    have h:Sum.elim (x.val∘Sum.inl) b=x.val:=by
      funext k;cases k with
      | inl i=>rfl
      | inr j=>exact ((pin_value b y.val).mp hh.2 j).symm
    let u: {w:Input n→Bool//(gate n).body.run (BoolGate.interpret w) (gate n).output=true}:=⟨Sum.elim (x.val∘Sum.inl) b,h.symm ▸ x.property⟩
    have back_:e.symm u=v:=e.injective ((e.apply_symm_apply u).trans (Subtype.ext h))
    apply Subtype.ext
    change (e.symm u).val=v.val
    exact congrArg (fun a:cmpModels n=>a.val) back_
  right_inv x:=by
    apply Subtype.ext;funext i
    exact congrArg (fun s=>s.val (.inl i)) ((evalEquiv n).apply_symm_apply
      ⟨Sum.elim x.val b,(accepts _).mpr x.property⟩)

theorem original {n:ℕ} (b:Fin n→Bool):Nat.card (models b)=FiniteThreshold.number b:=
  (Nat.card_congr (witnesses b)).trans (FiniteThreshold.threshold_count _ _ (FiniteThreshold.number_lt _).le)
theorem each (n:ℕ) (B:Fin (2^n)):Nat.card (models (FiniteThreshold.digits n B.val))=B.val:=by rw [original,FiniteThreshold.number_digits _ _ B.isLt]
end Paper7.OrdinaryMenuThreshold
#print axioms Paper7.OrdinaryMenuThreshold.original
#print axioms Paper7.OrdinaryMenuThreshold.each
