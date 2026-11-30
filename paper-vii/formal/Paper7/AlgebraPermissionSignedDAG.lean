import Paper7.AlgebraPermissionSignedParts

/-! Add the two canonical sign wires to an actual indexed shared DAG.
Each multiplication uses four binary products and two additions.
Old wire references survive, including arbitrary fan-out. -/
namespace Paper7.PermissionSignedDAG
open SharedCircuit ArithmeticCompilation PermissionSignedParts MvPolynomial
noncomputable section
variable {I K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
structure Bank (I K:Type)(n:ℕ) where
  len:ℕ
  body:Program (ArithGate I K) len
  port:Fin n→Bool→Fin len

variable {n:ℕ}(b:Bank I K n)
def pos (i:Fin n):Fin b.len:=b.port i false
def neg (i:Fin n):Fin b.len:=b.port i true
def two (g h:ArithGate I K b.len):Bank I K (n+1):=
  ⟨b.len+2,(b.body.push g).push (reindexGate Fin.succ h),Fin.cases
    (fun side=>if side then 0 else (0:Fin (b.len+1)).succ) (fun i side=>(b.port i side).succ.succ)⟩

def product (i j:Fin n):Bank I K (n+1):=
  let a:=b.body.push (.mul (pos b i) (pos b j))
  let c:=a.push (.mul (neg b i).succ (neg b j).succ)
  let d:=c.push (.add (0:Fin (b.len+1)).succ 0)
  let e:=d.push (.mul (pos b i).succ.succ.succ (neg b j).succ.succ.succ)
  let f:=e.push (.mul (neg b i).succ.succ.succ.succ (pos b j).succ.succ.succ.succ)
  ⟨b.len+6,f.push (.add (0:Fin (b.len+4)).succ 0),Fin.cases
    (fun side=>if side then 0 else (0:Fin (b.len+3)).succ.succ.succ)
    (fun k side=>(b.port k side).succ.succ.succ.succ.succ.succ)⟩

def complement (i:Fin n):Bank I K (n+1):=
  ⟨b.len+2,(b.body.push (.constant 1)).push (.add 0 (neg b i).succ),Fin.cases
    (fun side=>if side then (pos b i).succ.succ else 0) (fun j side=>(b.port j side).succ.succ)⟩

def step:ArithGate I K n→Bank I K (n+1)
  | .input i=>two b (.input i) (.constant 0)
  | .constant r=>two b (.constant (max r 0)) (.constant (max (-r) 0))
  | .add i j=>two b (.add (pos b i) (pos b j)) (.add (neg b i) (neg b j))
  | .sub i j=>two b (.add (pos b i) (neg b j)) (.add (neg b i) (pos b j))
  | .mul i j=>product b i j
  | .oneMinus i=>complement b i

def compile :{n:ℕ}→Program (ArithGate I K) n→Bank I K n
  | _,.empty=>⟨0,.empty,Fin.elim0⟩
  | _,.push p g=>step (compile p) g

omit [IsStrictOrderedRing K] in
theorem cost {n:ℕ}(p:Program (ArithGate I K) n):(compile p).len≤6*n:=by
  induction p with
  | empty=>rfl
  | push p g ih=>cases g <;> simp only [compile,step,two,product,complement,Nat.mul_succ] <;> omega

def out (b:Bank I K n)(i:Fin n)(h:Bool):P I K:=b.body.formal.values X (b.port i h)

omit [IsStrictOrderedRing K] in
theorem previous (g:ArithGate I K n)(i:Fin n)(h:Bool):out (step b g) i.succ h=out b i h:=by cases g <;> rfl

omit [IsStrictOrderedRing K] in
theorem latest (g:ArithGate I K n)(h:Bool):
    out (step b g) 0 h=update g (out b) h:=by
  cases g <;> cases h <;>
    simp only [out,step,two,product,complement,update,pos,neg,Program.formal,Program.values,Program.mapConstants,
      Program.run,reindexGate,ArithGate.interpret,ArithGate.mapConstants,Fin.cases_zero,Fin.cases_succ,
      Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true,map_zero,map_one,zero_add]

omit [IsStrictOrderedRing K] in
theorem actual {n:ℕ}(p:Program (ArithGate I K) n):out (compile p)=parts p:=by
  induction p with
  | empty=>funext i;exact i.elim0
  | push p g ih=>
    funext i h;refine Fin.cases ?_ (fun j=>?_) i
    · exact (latest (compile p) g h).trans (congrArg (fun v=>update g v h) ih)
    · exact (previous (compile p) g j h).trans (congrFun (congrFun ih j) h)

def allowed {n:ℕ}:ArithGate I K n→Prop
  | .constant c=>0≤c
  | .sub .. | .oneMinus ..=>False
  | _=>True
def positive :{n:ℕ}→Program (ArithGate I K) n→Prop
  | _,.empty=>True
  | _,.push p g=>positive p ∧ allowed g

theorem monotone {n:ℕ}(p:Program (ArithGate I K) n):positive (compile p).body:=by
  induction p with
  | empty=>trivial
  | push p g ih=>cases g <;> simp [compile,step,two,product,complement,reindexGate,positive,allowed,ih]

#print axioms actual
#print axioms cost
#print axioms monotone
end
end Paper7.PermissionSignedDAG
