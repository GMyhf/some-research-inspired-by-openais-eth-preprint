import Paper7.DegreeThreeExactGadget

/-! Explicit names for the two constants, both polarities of every
declared variable and all five per-clause bits. Exact ordered occurrence
indices survive the numerical address conversion without quotienting. -/
namespace Paper7.DegreeThreeHamiltonian.ExactGate
variable {n m:ℕ}
abbrev Name (n m:ℕ):=(Fin 2⊕(Fin n×Fin 2))⊕(Fin m×Fin 5)
abbrev Row (n m:ℕ):=(Fin 1⊕Fin n)⊕(Fin m×Fin 4)

def vars (n m:ℕ):=2+n*2+m*5
def clauses (n m:ℕ):=1+n+m*4

def nameCode:Name n m≃Fin (vars n m):=
  (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv |>.sumCongr finProdFinEquiv).trans finSumFinEquiv

def rowCode:Row n m≃Fin (clauses n m):=(finSumFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

def F:Name n m:=.inl (.inl 0)
def T:Name n m:=.inl (.inl 1)
def lit (v:Fin n) (b:Bool):Name n m:=.inl (.inr (v,if b then 1 else 0))
def gate_ (c:Fin m) (k:Fin 5):Name n m:=.inr (c,k)
def arg (u:Option (Fin n×Bool)) (pol:Bool):Name n m:=match u with
  | none=>if pol then F else T
  | some (v,b)=>lit v (if pol then b else !b)

def localRow (A:Signed n m) (c:Fin m):Fin 4→Fin 3→Name n m:=
  ![![arg (A c 0) true,gate_ c 0,gate_ c 1],
    ![arg (A c 1) true,gate_ c 0,gate_ c 2],
    ![gate_ c 1,gate_ c 2,gate_ c 3],
    ![gate_ c 0,arg (A c 2) false,gate_ c 4]]

def line (A:Signed n m):Row n m→Fin 3→Name n m
  | .inl (.inl _)=>![T,F,F]
  | .inl (.inr v)=>![lit v true,lit v false,F]
  | .inr (c,j)=>localRow A c j

def table (A:Signed n m):ExactTable (vars n m) (clauses n m):=⟨fun c j=>nameCode (line A (rowCode.symm c) j)⟩
def valid (A:Signed n m) (x:Name n m→Bool):Prop:=∀r,one (x (line A r 0)) (x (line A r 1)) (x (line A r 2))

theorem coded (A:Signed n m) (z:Fin (vars n m)→Bool):(table A).Holds z↔valid A (z∘nameCode):=by
  constructor
  · intro h r;have e:=h (rowCode r)
    simpa [table,Fin.sum_univ_three,one,Function.comp_def] using e
  · intro h c;have e:=h (rowCode.symm c)
    simpa [table,Fin.sum_univ_three,one,Function.comp_def] using e

theorem appears (A:Signed n m) (v:Name n m):∃r j,line A r j=v:=by
  rcases v with (k|⟨i,k⟩)|⟨c,k⟩
  · fin_cases k
    · exact ⟨.inl (.inl 0),1,rfl⟩
    · exact ⟨.inl (.inl 0),0,rfl⟩
  · fin_cases k
    · exact ⟨.inl (.inr i),1,rfl⟩
    · exact ⟨.inl (.inr i),0,rfl⟩
  · fin_cases k
    · exact ⟨.inr (c,0),1,rfl⟩
    · exact ⟨.inr (c,0),2,rfl⟩
    · exact ⟨.inr (c,1),2,rfl⟩
    · exact ⟨.inr (c,2),2,rfl⟩
    · exact ⟨.inr (c,3),2,rfl⟩

theorem live (A:Signed n m):(table A).Live:=by
  intro v;obtain ⟨r,j,eq⟩:=appears A (nameCode.symm v)
  refine ⟨rowCode r,j,?_⟩;simp [table,eq]

def bitsAt (A:Signed n m) (x:Fin n→Bool) (c:Fin m):Fin 5→Bool:=
  values (bit x (A c 0)) (bit x (A c 1)) (bit x (A c 2))
def fill (A:Signed n m) (x:Fin n→Bool):Name n m→Bool
  | .inl (.inl k)=>decide (k=1)
  | .inl (.inr (v,k))=>if k=1 then x v else !(x v)
  | .inr (c,k)=>bitsAt A x c k

theorem argument (A:Signed n m) (x:Fin n→Bool) (u:Option (Fin n×Bool)) (b:Bool):
    fill A x (arg u b)=if b then bit x u else !(bit x u):=by
  rcases u with _|⟨v,t⟩
  · cases b <;>rfl
  · cases b <;>cases t <;>simp [fill,arg,lit,bit]

theorem primary (A:Signed n m) (x:Fin n→Bool):(fun i=>fill A x (lit i true))=x:=rfl

end Paper7.DegreeThreeHamiltonian.ExactGate
#print axioms Paper7.DegreeThreeHamiltonian.ExactGate.live
