import Paper7.MainExactParityLocal
import Paper7.MainMarkedCoordinates
import Paper7.BooleanSelectors

/-! One real unmarked jet vector on the eligible local row; then one product
of its owned markers and one multiplication per vector coordinate. -/
namespace Paper7.MainExactParity.Local
open TreeDescent HomogeneousCompilation FiniteArithmetic Polynomial MainGroups MainMeasurements MainReconstruction
open scoped BigOperators Polynomial Classical
variable {V F A:Type} {I:F→Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing A] [Algebra ℚ A]

abbrev Factors (L:Layout V F) (g:Fin L.ng):=↥(Finset.univ.filter (fun f:F=>L.owner f=g))
noncomputable def multiply (L:Layout V F) (g:Fin L.ng):Expr ℚ[X] (Factors L g×Unit):=
  finiteProd (fun f:Factors L g=>Expr.atom (.inl (f,())))
noncomputable def groupGraph (terms:∀f,List (Finset (I f))) (L:Layout V F) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L):Circuit ℚ[X] Empty Unit:=
  .seq (CircuitFamily.parallel (fun f:Factors L g=>factorGraph row t (joinBits L.coords z) B f.val (terms f.val)))
    (multiply L g).compile

theorem base_value (terms:∀f,List (Finset (I f))) (L:Layout V F) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L):
    (groupGraph terms L row t B g z).evalMap (mapRingHom (algebraMap ℚ A)) Empty.elim ()=
      groupValue L row t (localFactor (R:=A) terms) (fun _ _=>1) B g z:=by
  unfold groupGraph
  change (multiply L g).compile.evalMap _ _ ()=_
  rw [expr_compile,multiply,MainScalar.finiteProd_map]
  simp only [Expr.evalMap,Wire.evalMap,Sum.elim_inl,CircuitFamily.parallel_correct,factorGraph_value,
    groupValue,Finset.prod_const_one,map_one,one_mul]
  exact Finset.prod_coe_sort (Finset.univ.filter (fun f=>L.owner f=g))
    (fun f=>MvPolynomial.eval₂Hom C (fun i=>argument (R:=A) row t (joinBits L.coords z) B ⟨f,i⟩) (localFactor terms f))

omit [DecidableEq V] in
theorem base_cost (terms:∀f,List (Finset (I f))) (L:Layout V F) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L):
    (groupGraph terms L row t B g z).gates≤
      ∑ f:Factors L g,(((terms f.val).map Finset.card).sum*(2*Fintype.card V+2)+5*(terms f.val).length+1):=by
  let b (f:Factors L g):=((terms f.val).map Finset.card).sum*(2*Fintype.card V+2)+5*(terms f.val).length
  change _≤∑ f:Factors L g,(b f+1)
  rw [Finset.sum_add_distrib]
  simp only [groupGraph,Circuit.gates,CircuitFamily.parallel_cost,Expr.compile_ops,multiply,finiteProd_ops,
    Expr.ops,Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one]
  exact Nat.add_le_add_right (Finset.sum_le_sum (fun f _=>factorGraph_cost row t (joinBits L.coords z) B f.val (terms f.val))) _

noncomputable def bare {H:Type} (q:ℕ) (p:Circuit ℚ[X] Empty Unit):Circuit ℚ H (Fin (q+1)):=
  .seq (.wiring (fun i:Empty×Fin (q+1)=>i.1.elim)) (.seq (MainSupplied.jets q p) (.wiring (fun j=>.inl ((),j))))

theorem bare_value {H:Type} (q:ℕ) (p:Circuit ℚ[X] Empty Unit) (x:H→A) (j:Fin (q+1)):
    (bare q p).evalMap (algebraMap ℚ A) x j=readJet (q+1) j (takeJet _ (p.evalMap (mapRingHom (algebraMap ℚ A)) Empty.elim ())):=by
  let φ:=algebraMap ℚ A
  have toInput:((Circuit.wiring (fun i:Empty×Fin (q+1)=>i.1.elim):Circuit ℚ H _).evalMap φ x)=
      fun i=>readJet _ i.2 ((Empty.elim:Empty→Jet A (q+1)) i.1):=by funext i;exact i.1.elim
  change (MainSupplied.jets q p).evalMap φ _ ((),j)=_
  rw [toInput,MainSupplied.jets_correct]
  have empty_:(Empty.elim:Empty→Jet A (q+1))=takeJet _∘(Empty.elim : Empty → Polynomial A):=by funext e;exact e.elim
  rw [empty_,←BooleanSelectors.map_eval]
  
theorem bare_bound {H:Type} (q:ℕ) (p:Circuit ℚ[X] Empty Unit):(bare (H:=H) q p).gates≤2*(q+1)^2*p.gates:=by
  simp only [bare,Circuit.gates,zero_add,add_zero,MainSupplied.jets,MainSupplied.translate_charge]
  exact MainSupplied.charge_bound _ _ (MainSupplied.pair_bound q) p

noncomputable def marker (L:Layout V F) (M:Finset V) (g:Fin L.ng) (z:layoutBits L):Expr ℚ (V×Bool):=
  finiteProd (fun i:↥(MainMarkedReuse.owned L M g)=>Expr.atom (.inl (L.coords ⟨g,i.val⟩,decide (i.val∈z g))))
def scale (q:ℕ):Circuit ℚ (Fin (q+1)⊕Unit) (Fin (q+1)):=
  .bundle (fun j=>.gate .mul (.inl (.inr ())) (.inl (.inl j)))
noncomputable def rowCircuit (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L):Circuit ℚ (V×Bool) (Fin (q+1)):=
  .seq (.par (bare q (groupGraph terms L row t B g z)) (marker L M g z).compile) (scale q)

theorem local_value (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L) (w:V×Bool→A) (j:Fin (q+1)):
    (rowCircuit terms L M q row t B g z).evalMap (algebraMap ℚ A) w j=readJet (q+1) j
      (jetGroup L (q+1) row t (localFactor terms) (MainMarkedReuse.weight (R:=A) M (fun v b=>w (v,b))) B g z):=by
  change (marker L M g z).compile.evalMap _ w ()*(bare q _).evalMap _ w j=_
  rw [bare_value,expr_compile,base_value,jetGroup_eq,read_take,read_take]
  simp only [groupValue,Finset.prod_const_one,map_one,one_mul,coeff_C_mul,MainMarkedReuse.local_weight,
    Algebra.algebraMap_self_apply,marker,MainScalar.finiteProd_map,Expr.evalMap,Wire.evalMap,Sum.elim_inl]

theorem local_cost (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ) (row:(Σ f,I f)→V→ℚ[X])
    (t:ℚ) (B:Finset V) (g:Fin L.ng) (z:layoutBits L):
    (rowCircuit terms L M q row t B g z).gates≤
    2*(q+1)^2*(∑ f:Factors L g,(((terms f.val).map Finset.card).sum*(2*Fintype.card V+2)+5*(terms f.val).length+1))+M.card+(q+1):=by
  simp only [rowCircuit,Circuit.gates,marker,Expr.compile_ops,finiteProd_ops,Expr.ops,Finset.sum_const_zero,
    zero_add,scale,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,Fintype.card_coe]
  exact Nat.add_le_add_right (Nat.add_le_add ((bare_bound ..).trans (Nat.mul_le_mul_left _ (base_cost ..)))
    (MainMarkedReuse.owned_count ..)) _

end Paper7.MainExactParity.Local
#print axioms Paper7.MainExactParity.Local.local_value
#print axioms Paper7.MainExactParity.Local.local_cost
