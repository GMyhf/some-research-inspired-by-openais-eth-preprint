import Paper7.AlgebraNativePublicCNF
import Paper7.AlgebraNativePublicLocal

/-! The exact numerical canonical lift of each native CNF child is a
function only of the literal signs in its own physical clause group. -/
namespace Paper7.NativePublicCNFLocal
open NativeNetwork NativeShadow NativeShadow.Frozen NativePublicFamily NativeSigns
open DefinitionalCNF CNFCloning CNFPortNetwork SourceFormula MvPolynomial Finset
open scoped BigOperators Classical

variable {S B R V : Type} [CommRing S] [CommRing B] [CommRing R] [Algebra ℚ R]
  [Algebra TruncatedProbeMenu.Base B] [Fintype V] {I : Type} [Fintype I]
  (D : Order S B R) (F : CNF V) (G : Frozen S (NativeSigns.net (A:=B) F))
  (b : Module.Basis I TruncatedProbeMenu.Base B)

def owner (t : G.Point) (i : Position F) : Fin 64 := (G.views t).rg (.inr i.1)

omit [Fintype V] [Algebra TruncatedProbeMenu.Base B] in
theorem clause_local (s z : FixedClause.Signs F) (c : Fin F.length)
    (same : ∀ j, s ⟨c,j⟩=z ⟨c,j⟩) (x : PortPolynomial.Port (clauseEnd F) c → Bool) :
    NativePublicCNF.input F s (NativeSigns.clause (A:=B) F c x) =
      NativePublicCNF.input F z (NativeSigns.clause (A:=B) F c x) := by
  simp only [NativePublicCNF.input,NativeSigns.clause,map_sub,map_one,map_prod,NativeSigns.literal_eval]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [same j]

omit [Algebra TruncatedProbeMenu.Base B] in
theorem row_local (s z : FixedClause.Signs F) (t : G.Point) (g : Fin 64)
    (same : ∀ i, owner F G t i=g → s i=z i)
    (v : (NativeSigns.net (A:=B) F).V) (owned : (G.views t).rg v=g)
    (x : (NativeSigns.net (A:=B) F).E → Bool) :
    NativePublicCNF.input F s ((NativeSigns.net (A:=B) F).lval v x) =
      NativePublicCNF.input F z ((NativeSigns.net (A:=B) F).lval v x) := by
  rcases v with v|c
  · simp only [NativeSigns.net,SourceHost.subdivide,NativeNetwork.ofTables,NativeSigns.tables,
      WireCopies.table,map_sum]
    apply sum_congr rfl
    intro h _
    split <;> simp
  · change NativePublicCNF.input F s (NativeSigns.clause F c (fun p => x (p.val,true))) =
      NativePublicCNF.input F z (NativeSigns.clause F c (fun p => x (p.val,true)))
    exact clause_local F s z c (fun j => same ⟨c,j⟩ owned) (fun p => x (p.val,true))

omit [Algebra TruncatedProbeMenu.Base B] in
theorem column_local (s z : FixedClause.Signs F)
    (v : (NativeSigns.net (A:=B) F).W) (x : (NativeSigns.net (A:=B) F).E → Bool) :
    NativePublicCNF.input F s ((NativeSigns.net (A:=B) F).rval v x) =
      NativePublicCNF.input F z ((NativeSigns.net (A:=B) F).rval v x) := by
  change NativePublicCNF.input F s (if x (v,false)=x (v,true) then 1 else 0) =
    NativePublicCNF.input F z (if x (v,false)=x (v,true) then 1 else 0)
  split <;> simp

theorem factor_local (s z : FixedClause.Signs F) (p : ℕ) (t : G.Point) (j : G.Probe)
    (β : G.Choice p t) (g : Fin 64) (same : ∀ i, owner F G t i=g → s i=z i) :
    NativePublicCNF.factor D F G b p t j β g s = NativePublicCNF.factor D F G b p t j β g z := by
  exact NativePublicLocal.lift_eq D G b (NativePublicCNF.input F s) (NativePublicCNF.input F z)
    p t j β g (row_local F G s z t g same) (fun v _ => column_local F s z v)

def fill (t : G.Point) (g : Fin 64) (x : {i : Position F // owner F G t i=g} → Bool) :
    FixedClause.Signs F := fun i => if h : owner F G t i=g then x ⟨i,h⟩ else false

noncomputable def localFactor (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (x : {i : Position F // owner F G t i=g} → Bool) : R :=
  D.embed (NativePublicCNF.factor D F G b p t j β g (fill F G t g x))

theorem reads_group (p : ℕ) (t : G.Point) (j : G.Probe) (β : G.Choice p t)
    (g : Fin 64) (s : FixedClause.Signs F) :
    localFactor D F G b p t j β g (fun i => s i.val) =
      D.embed (NativePublicCNF.factor D F G b p t j β g s) := by
  apply congrArg D.embed
  apply factor_local D F G b _ s p t j β g
  intro i h
  simp only [fill,dif_pos h]

theorem local_expansion (p : ℕ) (s : FixedClause.Signs F) :
    D.embed (NativePublicCNF.terminal D F G b p s) =
      ∑ t : G.Point, ∑ j : G.Probe, ∑ β : G.Choice p t,
        NativePublicFamily.weight D G t j *
          ∏ g : Fin 64, localFactor D F G b p t j β g (fun i => s i.val) := by
  simp only [reads_group]
  exact NativePublicCNF.expanded D F G b p s

#print axioms clause_local
#print axioms row_local
#print axioms column_local
#print axioms factor_local
#print axioms reads_group
#print axioms local_expansion
end Paper7.NativePublicCNFLocal
