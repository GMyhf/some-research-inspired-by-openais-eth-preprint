import Paper7.MainExactParityGroup
import Paper7.MainScalarNodes

/-! Scalar circuits for the complete scheduled graph. A leaf in the actual
tuple iteration invokes its real local-vector producer. The correction signs,
truncated group arithmetic, node sharing and Hermite linear form are emitted. -/
namespace Paper7.MainExactParity.Machine
open TreeDescent HomogeneousCompilation FiniteArithmetic Polynomial MainGroups MainMeasurements
open MainScan MainReconstruction MainScalar
open scoped BigOperators Polynomial Classical
variable {V F A:Type} {I:F→Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing A] [Algebra ℚ A]

abbrev Key (L:Layout V F):=Finset V×Fin L.ng×layoutBits L
noncomputable def word (L:Layout V F) (E B:Finset V):Expr ℚ[X] (Key L):=
  finiteSum (fun y=>tupleExpr L.order (measure L.C L.D L.norm) (fixed L E)
    (fun g x=>Expr.atom (.inl (B,g,x))) y)
noncomputable def frame (L:Layout V F) (q:ℕ):Expr ℚ[X] (Key L):=
  setSum (Finset.univ.filter (fun E:Finset V=>E.card≤q)) (fun E=>setSum E.powerset (fun D=>
    .binary .mul (.atom (.inr (C ((-1:ℚ)^D.card)))) (word L E (E\D))))

noncomputable def meaning (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ)
    (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (w:V×Bool→A) (k:Key L):Jet A (q+1):=
  jetGroup L (q+1) row t (localFactor terms) (MainMarkedReuse.weight M (fun v b=>w (v,b))) k.1 k.2.1 k.2.2

theorem frame_value (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ)
    (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (w:V×Bool→A):
    (frame L q).evalMap ((takeJet _).comp (mapRingHom (algebraMap ℚ A))) (meaning terms L M q row t w)=
      node L q row t (localFactor terms) (MainMarkedReuse.weight M (fun v b=>w (v,b))):=by
  simp only [frame,setSum_eval,Expr.evalMap,Op.eval,Wire.evalMap,Sum.elim_inr,map_pow,map_neg,map_one,node]
  apply Finset.sum_congr rfl;intro E _
  apply Finset.sum_congr rfl;intro D _
  apply congrArg (_*·)
  simp only [word,MainScalar.finiteSum_map,tuple_eval,MainReconstruction.run,Expr.evalMap,Wire.evalMap,Sum.elim_inl,meaning]

noncomputable def nodeGraph (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ)
    (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ):Circuit ℚ (V×Bool) (Fin (q+1)):=
  JetGraph.compile q (fun k:Key L=>Local.rowCircuit terms L M q row t k.1 k.2.1 k.2.2) (frame L q)

theorem node_value (terms:∀f,List (Finset (I f))) (L:Layout V F) (M:Finset V) (q:ℕ)
    (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (w:V×Bool→A) (j:Fin (q+1)):
    (nodeGraph terms L M q row t).evalMap (algebraMap ℚ A) w j=readJet (q+1) j
      (node L q row t (localFactor terms) (MainMarkedReuse.weight M (fun v b=>w (v,b)))):=by
  unfold nodeGraph
  rw [JetGraph.value (algebraMap ℚ A) q _ (meaning terms L M q row t w) w
    (fun k j=>Local.local_value ..),frame_value]

noncomputable def readout (Q q:ℕ) (p:Fin Q→ℚ) (inj:Function.Injective p):Expr ℚ (Fin Q×Fin (q+1)):=
  finiteSum (fun z:Fin Q×Fin (q+1)=>Expr.binary .mul
    (.atom (.inr (MainHermite.weight p inj (q+1) z.1 z.2))) (.atom (.inl z)))
theorem readout_cost (Q q:ℕ) (p:Fin Q→ℚ) (inj:Function.Injective p):(readout Q q p inj).ops=2*Q*(q+1):=by
  simp [readout,finiteSum_ops,Expr.ops,Fintype.card_prod];ring

noncomputable def make (terms:∀f,List (Finset (I f))) (k:F→ℕ) (b Q:ℕ) (p:Fin Q→ℚ)
    (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V) (row:(Σ f,I f)→V→ℚ[X]):Circuit ℚ (V×Bool) Unit:=
  let q:=qex (budget terms k) b Q
  .seq (CircuitFamily.bundle Q (fun t=>nodeGraph terms (L t) M q row (p t))) (readout Q q p inj).compile

variable [∀f,Fintype (I f)] [∀f,DecidableEq (I f)]
theorem original (terms:∀f,List (Finset (I f))) (k:F→ℕ) (width:∀f T,T∈terms f→T.card≤k f)
    (b Q:ℕ) (hQ:0<Q) (p:Fin Q→ℚ) (inj:Function.Injective p) (L:Fin Q→Layout V F) (M:Finset V)
    (row:(Σ f,I f)→V→ℚ[X]) (coord:(Σf,I f)→V) (restore:∀i v,(row i v).eval 0=if v=coord i then 1 else 0)
    (bound:∀i v,(row i v).natDegree≤b) (kernel:∀t,ValidKernel (L t) row (p t)) (w:V×Bool→A):
    (make terms k b Q p inj L M row).evalMap (algebraMap ℚ A) w ()=
      ∑U:Finset V,if consistent terms coord U then mark (MainMarkedReuse.weight (R:=A) M (fun v b=>w (v,b))) U else 0:=by
  let q:=qex (budget terms k) b Q
  rw [scheduled terms k width b Q hQ p inj L row coord restore bound kernel]
  change (readout Q q p inj).compile.evalMap (algebraMap ℚ A) _ ()=_
  simp only [expr_compile,readout,MainScalar.finiteSum_map,Expr.evalMap,Op.eval,Wire.evalMap,Sum.elim_inl,
    Sum.elim_inr,Fintype.sum_prod_type,CircuitFamily.bundle_correct,node_value]
  rfl

end Paper7.MainExactParity.Machine
#print axioms Paper7.MainExactParity.Machine.original
