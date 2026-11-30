import Paper7.AlgebraNativeSignPrograms
import Paper7.AlgebraNativeFrozenPrefixes

/-! Count the positive final shifts in the recursive source computation.
The same schedule gives all literal inputs, the exact ordinary count
and the working-width bounds at the original square-root threshold. -/
noncomputable section
namespace Paper7.NativeShadow.Run
open NativeNetwork NativeFinite NativeRow
open scoped BigOperators Classical
variable {S A R J:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  {D:Order S A R} {H p:ℕ} {N:Net A}
def positiveDepth:{p:ℕ}→{N:Net A}→Run D H p N→ℕ
  | _,_,.leaf _ _ _=>0
  | p,_,.active _ _ _ G kids=>(if 0<G.poleBudget then 1 else 0)+
      G.childrenSup p (fun t j β g=>positiveDepth (kids t j β g))
theorem positive_bound (T:Run D H p N):positiveDepth T≤quotientDepth T:=by
  induction T with
  | leaf=>exact le_rfl
  | active p N on G kids ih=>
    change (if 0<G.poleBudget then 1 else 0)+_≤1+_
    refine Nat.add_le_add (by split <;>omega) ?_
    apply G.childrenSup_le;intro t j β g
    exact (ih t j β g).trans (G.le_childrenSup p (fun t j β g=>quotientDepth (kids t j β g)) t j β g)
variable [Algebra TruncatedProbeMenu.Base A] [Fintype J] (b:Module.Basis J TruncatedProbeMenu.Base A)
theorem active_return (p:ℕ) (N:Net A) (on:H<Fintype.card N.E) (G:Frozen S N)
    (kids:(t:G.Point)→(j:G.Probe)→(β:G.Choice p t)→(g:Fin 64)→Run D H (G.index p t) (G.child D p t j β g)) (w:ℕ):
    words b (.active p N on G kids) w=divide b w G.poleBudget
      (numerator (D.coeff.comp D.base) w (fun i=>G.work p w i.1) (fun i=>G.work_row p w i.1)
        (G.jetWords D p w (fun t j β g=>words b (kids t j β g) (G.work p w t)))):=rfl
end Paper7.NativeShadow.Run
namespace Paper7.NativeSigns
open NativeNetwork NativeOrder NativeShadow NativePrograms NativeFinite DefinitionalCNF TruncatedProbeMenu
  NativePrinted Polynomial
open scoped Polynomial Classical
variable {V:Type} [Fintype V] (F:CNF V) {f:Base[X]} (monic:f.Monic) (deg:0<f.natDegree)
  {ell s C:ℕ} (ext:0<ell) (T:Run (source monic deg ell (CNFCloning.Position F))
    (leafThreshold s (Nat.clog 2 s)) (Fintype.card V) (net (A:=Coeff f ell) F))
theorem printed_transport (size:0<s) (logpos:0<Nat.clog 2 s)
    (schedule:Run.printed (Nat.clog 2 s) T 0) (edges:Fintype.card (net (A:=Coeff f ell) F).E≤C*s)
    (prec:Fintype.card V+1≤C*s):
    Run.positiveDepth T≤(2*Nat.clog 2 C+Nat.clog 2 (Nat.clog 2 s)+5)/6 ∧
    T.workingMax (Fintype.card V+1)≤C*s+(2*C*s+1)*(80*C*s*(s+1)) ∧
    PrivateProgram (raw F) (List.replicate T.quotientDepth T.poleMax) (Fintype.card V+1)
      (fun σ=>coord (twoBasis monic deg ell) (Fintype.card V+1)
        (explicitWords monic deg (raw F) T σ (Fintype.card V+1)) (⟨0,deg⟩,⟨0,ext⟩)) ∧
    ∀σ:FixedClause.Signs F,Run.inputLegal (twoBasis monic deg ell) (numericOrder monic deg ell)
      (MvPolynomial.eval (fun i=>(raw F i σ:Coeff f ell))) T (Fintype.card V+1) ∧
      (coord (twoBasis monic deg ell) (Fintype.card V+1)
        (explicitWords monic deg (raw F) T σ (Fintype.card V+1)) (⟨0,deg⟩,⟨0,ext⟩)).val=
      Fintype.card {z:V→Bool//Holds (FixedClause.repaint F σ) z}:=
  ⟨(T.positive_bound).trans (T.printed_quotientDepth logpos edges),T.original_polynomial_width size schedule edges prec,
    count_program F monic deg ext T,fun σ=>⟨sign_legal F monic deg T σ,sign_count F monic deg ext T σ⟩⟩
end Paper7.NativeSigns
#print axioms Paper7.NativeShadow.Run.active_return
#print axioms Paper7.NativeSigns.printed_transport
