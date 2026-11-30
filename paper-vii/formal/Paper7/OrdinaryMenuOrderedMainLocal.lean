import Paper7.OrdinaryMenuOrderedLocal
import Paper7.MainCNFFactors
import Paper7.AlgebraJetEntrances

/-! The untruncated direct MAIN group polynomial reads exactly its own
physical clause signs on the chronological padded source. The input
position type and every public row polynomial stay fixed under repainting. -/
set_option maxHeartbeats 1400000
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedMainLocal
open DefinitionalCNF CNFCloning OrdinaryPermissions CopyCuts SourceFormula
open OrdinaryMenuCore.Padded OrderedLocal MainGroups Polynomial MvPolynomial Finset
open scoped Classical BigOperators Polynomial

variable {X R : Type} [CommRing R]

def factors (F : CNF X) (signs : FixedClause.Signs F) (f : Fin F.length) :
    MvPolynomial (Fin F[f].length) R :=
  1-∏j : Fin F[f].length,if signs ⟨f,j⟩ then 1-MvPolynomial.X j else MvPolynomial.X j

theorem original_factor (F : CNF X) (f : Fin F.length) :
    factors (R:=R) F (fun p => F[p.1][p.2].2) f=MainCNF.factors F f := rfl

theorem factor_local (F : CNF X) (x y : FixedClause.Signs F) (f : Fin F.length)
    (same : ∀j,x ⟨f,j⟩=y ⟨f,j⟩) :
    factors (R:=R) F x f=factors F y f := by
  unfold factors
  congr 1
  apply prod_congr rfl
  intro j _
  rw [same j]

theorem actual_clause {n : ℕ} (vars : Fin n → X) (signs : Fin n → Bool) :
    let C:=List.ofFn (fun j => (vars j,signs j))
    let e:Fin C.length≃Fin n:=finCongr List.length_ofFn
    MvPolynomial.rename e (MainCNF.clausePoly (R:=R) C)=
      1-∏j : Fin n,if signs j then 1-MvPolynomial.X j else MvPolynomial.X j := by
  intro C e
  simp only [MainCNF.clausePoly,map_sub,map_one,map_prod]
  congr 1
  rw [←e.symm.prod_comp]
  apply prod_congr rfl
  intro j _
  have lit : C[(e.symm j).val].2=signs j := by
    simp only [C,List.getElem_ofFn]
    rfl
  unfold MainCNF.reject
  rw [lit]
  split <;> simp

variable [Fintype X] [DecidableEq X] [Algebra ℚ R]

theorem group_local (F : CNF X) (L : Layout X (Fin F.length))
    (row : (Position F)→X→ℚ[X]) (t : ℚ) (weight : X→Bool→R)
    (B : Finset X) (g : Fin L.ng) (z : layoutBits L)
    (x y : FixedClause.Signs F)
    (same : ∀q : Position F,L.owner q.1=g→x q=y q) :
    groupValue L row t (factors F x) weight B g z=
      groupValue L row t (factors F y) weight B g z := by
  unfold groupValue
  congr 1
  apply prod_congr rfl
  intro f hf
  have owned : L.owner f=g := (mem_filter.mp hf).2
  rw [factor_local F x y f (fun j => same ⟨f,j⟩ owned)]

variable (p : OrderedExtents.Input) {k : ℕ} (fixed : Fin k → Bool)
  (L : Layout (Fin p.n ⊕ Fin k) (Fin (host p.F fixed).length))
  (row : Position (host p.F fixed) → (Fin p.n ⊕ Fin k) → ℚ[X])
  (t : ℚ) (weight : (Fin p.n ⊕ Fin k) → Bool → R)
  (B : Finset (Fin p.n ⊕ Fin k)) (z : layoutBits L)

def owner (e : Port p.N p.k) : Fin L.ng :=
  L.owner (clause p.F fixed (p.pins e).1)

def value (g : Fin L.ng) (x : Port p.N p.k → Bool) : R[X] :=
  groupValue L row t (factors (host p.F fixed) (OrderedLocal.signs p fixed x)) weight B g z

theorem positive_local (g : Fin L.ng) (x y : Port p.N p.k → Bool)
    (same : ∀e,owner p fixed L e=g→x e=y e) :
    value p fixed L row t weight B z g x=value p fixed L row t weight B z g y := by
  apply group_local
  exact OrderedLocal.signs_local p fixed L.owner x y g same

def fill (g : Fin L.ng) (x : {e : Port p.N p.k // owner p fixed L e=g} → Bool) :
    Port p.N p.k → Bool :=
  fun e => if h : owner p fixed L e=g then x ⟨e,h⟩ else false

def localGroup (g : Fin L.ng) (x : {e : Port p.N p.k // owner p fixed L e=g} → Bool) : R[X] :=
  value p fixed L row t weight B z g (fill p fixed L g x)

theorem reads_group (g : Fin L.ng) (x : Port p.N p.k → Bool) :
    localGroup p fixed L row t weight B z g (fun e => x e.val)=
      value p fixed L row t weight B z g x := by
  apply positive_local
  intro e he
  simp only [fill,dif_pos he]

theorem complete_product (x : Port p.N p.k → Bool) :
    (∏g,localGroup p fixed L row t weight B z g (fun e => x e.val))=
      ∏g,value p fixed L row t weight B z g x := by
  simp only [reads_group]

theorem retained_jet {J : ℕ} (read : Fin J → R) (x : Port p.N p.k → Bool) :
    JetEntrances.read read (∏g,localGroup p fixed L row t weight B z g (fun e => x e.val))=
      JetEntrances.read read (∏g,value p fixed L row t weight B z g x) := by
  rw [complete_product]

end Paper7.OrdinaryMenuPublic.OrderedMainLocal
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainLocal.actual_clause
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainLocal.positive_local
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainLocal.reads_group
#print axioms Paper7.OrdinaryMenuPublic.OrderedMainLocal.retained_jet
