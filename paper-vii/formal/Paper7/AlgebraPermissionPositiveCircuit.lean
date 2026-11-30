import Paper7.AlgebraPermissionSignedDAG

/-! Positivity is certified on the emitted gate and constant syntax.
Homogeneous convolution on the sign-split program introduces no
subtractions or negative constants. -/
namespace Paper7.PermissionPositiveCircuit
open TreeDescent HomogeneousCompilation SharedCircuit PermissionSignedDAG PermissionSignedParts
open MvPolynomial
noncomputable section
variable {I O K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]

def wire : Wire K I→Prop
  | .inl _=>True
  | .inr c=>0≤c
def expr : Expr K I→Prop
  | .atom w=>wire w
  | .binary _ a b=>expr a ∧ expr b
def safe :{I O:Type}→Circuit K I O→Prop
  | _,_,.wiring f=>∀i,wire (f i)
  | _,_,.gate _ a b=>wire a ∧ wire b
  | _,_,.seq p q | _,_,.par p q=>safe p ∧ safe q
  | _,_,.bundle ps=>∀i,safe (ps i)

omit [IsStrictOrderedRing K] in
theorem expression (e:Expr K I)(pos:expr e):safe e.compile:=by
  induction e with
  | atom w=>exact fun _=>pos
  | binary o a b ia ib=>exact ⟨⟨ia pos.1,ib pos.2⟩,True.intro,True.intro⟩

omit [IsStrictOrderedRing K] in
theorem sum_expr (m:ℕ)(f:Fin m→Expr K I)(ok:∀i,expr (f i)):expr (sumExpr m f):=by
  induction m with
  | zero=>exact le_rfl
  | succ m ih=>exact ⟨ok 0,ih (fun i=>f i.succ) (fun i=>ok _)⟩

omit [IsStrictOrderedRing K] in
theorem gate {n d:ℕ}(g:ArithGate I K n)(ok:allowed g)(k:Fin (d+1)):expr (gateCoefficient g k):=by
  cases g with
  | input i=>simp only [gateCoefficient];split;trivial;exact le_rfl
  | constant c=>change 0≤(if k.val=0 then c else 0);split;exact ok;exact le_rfl
  | add i j=>exact ⟨True.intro,True.intro⟩
  | sub i j=>exact ok.elim
  | mul i j=>exact sum_expr _ _ (fun _=>⟨True.intro,True.intro⟩)
  | oneMinus i=>exact ok.elim

omit [IsStrictOrderedRing K] in
theorem appended {n d:ℕ}(g:ArithGate I K n)(ok:allowed g):safe (appendCoefficients (d:=d) g):=by
  refine ⟨⟨fun _=>True.intro,fun j=>expression _ (gate g ok j)⟩,?_⟩
  rintro (i|⟨i,k⟩);exact True.intro;exact Fin.cases True.intro (fun _=>True.intro) i

omit [IsStrictOrderedRing K] in
theorem table (d:ℕ){n:ℕ}(p:Program (ArithGate I K) n)(ok:positive p):safe (compileCoefficients d p):=by
  induction p with
  | empty=>rintro (i|⟨i,j⟩);exact True.intro;exact i.elim0
  | push p g ih=>exact ⟨ih ok.1,appended g ok.2⟩

omit [IsStrictOrderedRing K] in
theorem extraction (d:ℕ){n:ℕ}(p:Program (ArithGate I K) n)(ok:positive p)(i:Fin n):safe (extract d p i):=
  ⟨table d p ok,fun _=>True.intro⟩

variable {J:Type}
omit [IsStrictOrderedRing K] in
theorem wire_value (w:Wire K I)(good:wire w)(x:I→P J K)(nn:∀i,Nonneg (x i)):
    Nonneg (Wire.evalMap C x w):=by cases w with | inl i=>exact nn i | inr t=>exact nonnegC t good

theorem value (p:Circuit K I O)(good:safe p)(x:I→P J K)(nn:∀i,Nonneg (x i)):
    ∀o,Nonneg (p.evalMap C x o):=by
  induction p with
  | wiring f=>exact fun i=>wire_value (f i) (good i) x nn
  | gate op a b=>intro _;cases op
                 · exact nonneg_add (wire_value a good.1 x nn) (wire_value b good.2 x nn)
                 · exact nonneg_mul (wire_value a good.1 x nn) (wire_value b good.2 x nn)
  | seq a b ia ib=>exact ib good.2 _ (ia good.1 x nn)
  | par a b ia ib=>rintro (i|j);exact ia good.1 x nn i;exact ib good.2 x nn j
  | bundle ps ih=>exact fun i=>ih i (good i) x nn ()

#print axioms extraction
#print axioms value
end
end Paper7.PermissionPositiveCircuit
